"""Search normalized complex coefficients on the nine ternary graph characters."""
import argparse
from pathlib import Path
import numpy as np
from trit_opt import OMEGA, cost, cuts, export_eisenstein, objective

HERE = Path(__file__).resolve().parent

def search(v, frames, steps, temperature):
    residual, gradient = objective(v, frames, temperature)
    perturbation = np.zeros_like(v)
    perturbation[7,3] = 1e-6j
    above = cost(objective(v+perturbation,frames,temperature)[0],temperature)
    below = cost(objective(v-perturbation,frames,temperature)[0],temperature)
    assert abs((above-below)/2e-6 - gradient[7,3].imag) < 1e-5

    def tangent(point, vector):
        return vector - point*(np.vdot(point,vector).real/9)

    gradient = tangent(v,gradient)
    direction = -gradient
    step = .05
    for i in range(steps+1):
        if i % 10 == 0 or i == steps:
            print(i, residual.min(), residual.mean(), residual.max(), flush=True)
        if i == steps:
            break
        slope = np.vdot(gradient,direction).real
        if slope >= 0:
            direction = -gradient
            slope = -np.vdot(gradient,gradient).real
        while step > 1e-12:
            trial = v + step*direction
            trial *= 3/np.linalg.norm(trial)
            updated, new_gradient = objective(trial,frames,temperature)
            if cost(updated,temperature) <= cost(residual,temperature)+1e-4*step*slope:
                break
            step *= .5
        else:
            break
        new_gradient = tangent(trial,new_gradient)
        beta = max(0,np.vdot(new_gradient,new_gradient-tangent(trial,gradient)).real /
                     np.vdot(gradient,gradient).real)
        direction = -new_gradient + (beta if i%40 else 0)*tangent(trial,direction)
        v,residual,gradient = trial,updated,new_gradient
        step = min(.6,step*1.25)
    return v

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps',type=int,required=True)
    parser.add_argument('--temperature',type=float,required=True)
    parser.add_argument('--initial',type=Path)
    parser.add_argument('--save',type=Path)
    parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    if args.initial:
        v=np.load(args.initial)
        assert v.shape == (256,9) and abs(np.linalg.norm(v)-3) < 1e-10
    else:
        z=np.loadtxt(HERE/'trit_opt_coefficients.txt',dtype=np.int64).reshape(256,9,2)
        v=z[:,:,0]+OMEGA*z[:,:,1]
        v *= 3/np.linalg.norm(v)
    v=search(v,list(cuts()),args.steps,args.temperature)
    if args.save:
        np.save(args.save,v)
    if args.export:
        export_eisenstein(v,args.export)
