"""Stress-test the frozen KTC plan against many random equal-size subsets."""

import json

import numpy as np

from .real_tank import ROOT, design, learn, read, reference, split


def run(draws=128):
    plan = json.loads((ROOT / "benchmarks" / "tank_plan.json").read_text())
    j, m, ref = reference()
    h, _ = design(j, m, plan["contact_fit"], plan["gain_fit"])
    pool, hold = split(j)
    assert hold.tolist() == plan["held_out_zero_based"] and pool.tolist() == plan["unique_pool"]
    targets = np.stack([read("data" + str(k))["Uel"].reshape(76, 31) - ref for k in range(1, 5)])

    def errors(ids):
        predicted = [h[hold] @ learn(h, d[ids], ids, plan["ridge_noise_scale"]) for d in targets]
        return np.linalg.norm(predicted - targets[:, hold], axis=(1, 2)) / np.linalg.norm(
            targets[:, hold], axis=(1, 2)
        )

    rng = np.random.default_rng(246802)
    active = errors(plan["active"])
    passive = np.array([errors(rng.choice(pool, 12, replace=False)) for _ in range(draws)])
    stats = {
        "design": "frozen block D-optimal, 12 unique injection groups",
        "random_seed": 246802,
        "random_subsets": draws,
        "designed": active.tolist(),
        "designed_mean": float(active.mean()),
        "random_mean": passive.mean(axis=0).tolist(),
        "random_grand_mean": float(passive.mean()),
        "per_phantom_random_p10_p50_p90": np.quantile(passive, [0.1, 0.5, 0.9], axis=0).T.tolist(),
        "designed_better_counts": (active < passive).sum(axis=0).tolist(),
        "designed_lower_mean_count": int((active.mean() < passive.mean(axis=1)).sum()),
    }
    return stats


if __name__ == "__main__":
    data = json.dumps(run(), indent=2)
    (ROOT / "benchmarks" / "tank_comparison.json").write_text(data + "\n")
    print(data)
