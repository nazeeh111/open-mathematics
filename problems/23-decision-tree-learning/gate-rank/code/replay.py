"""Compare deterministic reports byte for byte. Run with Python 3.10 or later."""
from argparse import ArgumentParser
from json import loads
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
RUNS = {
    'lookahead_figures': 'verify_figures.py',
    'lookahead_census': 'verify_lookahead.py census',
    'lookahead_schedules': 'verify_lookahead.py schedules',
    'lookahead_streams': 'verify_lookahead.py streams',
    'address_columns': 'verify_addresses.py columns',
    'address_switching': 'verify_addresses.py switching',
    'address_spectral': 'verify_addresses.py spectral',
    'address_addresses': 'verify_addresses.py addresses',
    'sample_limit': 'verify_sample_limit.py',
    'layers': 'verify_layers.py',
    'layers_cases': 'verify_layers.py --cases',
    'integrity_graph': 'verify_integrity.py graph',
    'integrity_thin': 'verify_integrity.py thin',
    'integrity_cover': 'verify_integrity.py cover',
    'integrity_serial': 'verify_integrity.py serial',
    'integrity_cases': 'verify_integrity.py cases',
    'integrity_learn': 'verify_integrity.py learn',
    'frequent_estimates': 'verify_frequent.py estimates',
    'frequent_learn': 'verify_frequent.py learn',
    'frequent_product': 'verify_frequent.py product',
    'frequent_cut': 'verify_frequent.py cut',
    'frequent_cases': 'verify_frequent.py cases',
    'frequent_races_13': 'verify_frequent.py races --seed 13',
    'frequent_races_149': 'verify_frequent.py races --seed 149',
    'frequent_races_1093': 'verify_frequent.py races --seed 1093',
    'selector_exact_0': 'verify_selector_exact.py census --n 0',
    'selector_exact_1': 'verify_selector_exact.py census --n 1',
    'selector_exact_2': 'verify_selector_exact.py census --n 2',
    'selector_exact_3': 'verify_selector_exact.py census --n 3',
    'selector_exact_4': 'verify_selector_exact.py census --n 4',
    'selector_exact_5': 'verify_selector_exact.py census --n 5',
    'selector_exact_nests': 'verify_selector_exact.py nests',
    'selector_prices': 'verify_selector_exact.py prices',
    'selector_endpoints': 'verify_selector_groups.py endpoints',
    'selector_weighted': 'verify_selector_groups.py weighted',
    'selector_transient': 'verify_selector_groups.py transient',
    'activation_direct': 'verify_activation_projection.py direct',
    'activation_deferred': 'verify_activation_projection.py deferred',
    'activation_geometry': 'verify_activation_projection.py geometry',
    'activation_words': 'verify_activation_projection.py words',
    'activation_project': 'verify_activation_projection.py project',
    'records': 'verify_records.py',
    'priority': 'verify_priority.py',
    'histories': 'verify_histories.py',
    'histories_cases': 'verify_histories.py --examples',
    'histories_rare': 'verify_histories.py --rare',
    'histories_selection': 'verify_histories.py --select',
    'histories_weights': 'verify_histories.py --weights',
    'experiments': 'verify_experiments.py',
    'experiments_local': 'verify_experiments.py --local',
    'sections': 'verify_sections.py',
    'sections_triples': 'verify_sections.py --only 5 --cap 3',
    'sections_weights': 'verify_sections.py --weights',
    'sections_cross': 'verify_sections.py --weights --only 5 --stop 500',
    'sections_cases': 'verify_sections.py --examples',
    'sections_wide': 'verify_sections.py --single',
    'mixed_graphs': 'verify_mixed.py --graphs',
    'mixed_six': 'verify_mixed.py --graphs --only 6 --start 32400',
    'mixed_coefficients': 'verify_mixed.py --coeff',
    'mixed_coefficients_five': 'verify_mixed.py --coeff --only 5 --stop 320',
    'mixed_gap': 'verify_mixed.py --thresholds',
    'mixed_local': 'verify_mixed.py --local',
    'mixed_cases': 'verify_mixed.py',
    'reuse': 'verify_reuse.py',
    'samples': 'verify.py --samples',
    'coupling': 'verify_coupling.py',
    'ranks': 'verify_ranks.py',
    'compositions': 'verify_gates.py --classes --composed 32',
    'class_families': 'verify_classes.py',
    'greedy': 'verify_greedy.py',
    'classes': 'verify_gates.py --classes',
    'pairs': 'verify.py',
    'pool_compositions': 'verify_gates.py --counts --composed 32',
    'pool_families': 'verify_counts.py',
    'pool': 'verify_gates.py --counts',
    'arity_compositions': 'verify_gates.py --composed 32',
    'arity_families': 'verify_families.py',
    'arity': 'verify_gates.py',
    'flat': 'verify_flat.py',
    'tail': 'verify_tail.py',
    'optimum': 'verify_optimum.py',
    'dual': 'verify_dual.py',
    'splits': 'verify_splits.py',
    'combined': 'verify_combined.py',
    'second_limit': 'verify_combined.py --dimension 4 --limit 2',
    'address_pairs': 'verify_combined.py --address',
    'local': 'verify_local.py',
    'local_extra': 'verify_local.py --extra',
    'lifted': 'verify_lifted.py',
    'lifted_extra': 'verify_lifted.py --extra',
    'separated': 'verify_separated.py',
    'separated_extra': 'verify_separated.py --extra',
    'dominance': 'verify_dominance.py',
    'rank_steps': 'verify_rank_steps.py',
    'rank_lifts': 'verify_rank_lifts.py',
    'rank_extra': 'verify_rank_lifts.py --extra',
    'cycle': 'verify_cycle.py',
    'cycle_26': 'verify_cycle.py --learn 3',
    'substitution': 'verify_substitute.py',
    'adaptive': 'verify_adaptive.py',
    'adaptive_extra': 'verify_adaptive.py --extra',
    'bipartite': 'verify_bipartite.py',
    'interaction': 'verify_interaction.py',
    'joint_cycle': 'verify_residual.py --cycle',
    'joint': 'verify_residual.py',
    'shadow_extra': 'verify_shadow.py --extra',
    'shadow': 'verify_shadow.py',
    'forgetting': 'verify_forgetting.py',
    'faces': 'verify_faces.py',
    'discovery': 'verify_faces.py --guard',
    'block': 'verify_block.py',
    'subset': 'verify_subset.py',
    'guard': 'verify_guard.py',
    'signed': 'verify_fractional.py --examples',
    'fractional': 'verify_fractional.py',
    'frequency': 'verify_frequency.py',
    'partial': 'verify_partial_gates.py',
    'partial_pairs': 'verify_partial_gates.py --incomplete',
    'partial_blocks': 'verify_partial_gates.py --fixtures',
    'incidence': 'verify_incidence.py',
    'incidence_large': 'verify_incidence.py --large',
    'incidence_stress': 'verify_incidence.py --stress',
    'selector': 'verify_selector.py',
    'classes_count': 'verify_count_classes.py',
    'classes_five': 'verify_count_classes.py --only 5',
    'classes_cases': 'verify_count_classes.py --fixtures',
    'merging': 'verify_merge.py',
    'cliques': 'verify_cliques.py',
    'slots': 'verify_slot_search.py',
    'slots_five': 'verify_slot_search.py --only 5',
    'slots_cases': 'verify_slot_search.py --fixtures',
    'slots_partial': 'verify_slot_search.py --partial',
    'slots_tables': 'verify_slot_search.py --tables',
    'controls': 'verify_controls.py',
    'controls_five': 'verify_controls.py --only 5',
    'controls_weights': 'verify_controls.py --weights',
    'controls_examples': 'verify_controls.py --examples',
}


def check(name):
    cmd = RUNS[name].split()
    expected = (HERE / 'evidence' / (name + '.jsonl')).read_bytes()
    for row in expected.splitlines():
        loads(row)
    if not expected:
        raise ValueError('empty evidence for ' + name)
    print('Running', ' '.join(cmd), flush=True)
    actual = subprocess.check_output([sys.executable, '-B', *cmd], cwd=HERE)
    if actual != expected:
        print(actual.decode(), file=sys.stderr)
        raise ValueError('report changed for ' + name)
    print('Verified', name, flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--only', nargs='+', choices=tuple(RUNS))
    args = parser.parse_args()
    for name in args.only or RUNS:
        check(name)
