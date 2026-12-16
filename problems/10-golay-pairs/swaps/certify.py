"""Generate explicit kernel-checkable XOR inclusions and branch closures."""
from pathlib import Path
import argparse
import json
from hashlib import sha256
from check import W3,W11,Z3,Z11,normalize,form

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def explain(given,targets):
    # Pivots are chosen by the largest set bit, unlike the projection.
    piv={}
    for i,z in enumerate(given):
        witness=1<<i
        while z:
            h=z.bit_length()
            if h not in piv:
                piv[h]=(z,witness)
                break
            a,b=piv[h]
            z^=a
            witness^=b
    answers=[]
    for original in targets:
        z,witness=original,0
        while z:
            a,b=piv[z.bit_length()]
            z^=a
            witness^=b
        total=0
        for j,row in enumerate(given):
            if (witness>>j)&1:
                total^=row
        assert total==original
        answers.append(witness)
    return answers


def derive(d,comparison):
    W,Z=(W3,Z3) if d==3 else (W11,Z11)
    w=len(W)
    left,step=form(W,Z,8,2,comparison)
    assert w in (12,44)
    steps=2 if d==3 else 26
    back=1 if d==3 else 2
    assert comparison in [1,2,3]
    def equality(x,y):
        return tuple((2<<(w*x+i))^(2<<(w*y+i)) for i in range(w))
    even=equality(2,1)+equality(3,0)
    odd=equality(2,3)+equality(4,1)+equality(5,0)
    states=[left]
    proof=[]
    for i in range(steps):
        s=states[-1]
        t=normalize(s+step,2*w)
        right=[((r>>1)<<(2*w+1))|(r&1) for r in t]
        incl=explain(s+step,right)
        e=explain(s+even,[1])[0]
        o=explain(s+step+odd,[1])[0]
        if i+1==steps:
            assert states[back]==t
        else:
            assert t not in states
            states.append(t)
        proof.append((incl,e,o))
    return w,step,states,proof,back


def array(data):
    return '[\n    '+',\n    '.join(','.join(map(hex,data[i:i+4])) for i in range(0,len(data),4))+']'


def member(n):
    return 'List.mem_cons_of_mem _ ('*n+'List.mem_cons_self ..'+')'*n


def module(d,comparison):
    w,step,states,proof,back=derive(d,comparison)
    name=f'Move{d}_{comparison+1}'
    lines=['import Transfer','open MoveTransfer','namespace '+name,
           'set_option Elab.async false','set_option maxHeartbeats 0',
           'set_option maxRecDepth 30000','',f'def transition : List Nat := {array(step)}']
    for j,state in enumerate(states):
        lines += ['',f'def r{j} : List Nat := {array(state)}']
    for i,(comb,e,o) in enumerate(proof):
        j=i+1 if i+1<len(states) else back
        lines+=['',f'theorem link{i} : Checked {w} transition r{i} r{j} := by',
                f'  refine ⟨{array(comb)}, {hex(e)}, {hex(o)}, ?_, ?_, ?_⟩ <;> decide +kernel']
    names=','.join('r'+str(i) for i in range(len(states)))
    cases='|'.join('rfl' for _ in states)
    lines+=['',f'def states : List (List Nat) := [{names}]',
            f'theorem result : Closed {w} transition r0 := by',
            '  apply assemble (L:=states) _ (List.mem_cons_self ..)',
            '  intro R h',
            '  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+cases]
    for i in range(len(states)):
        j=i+1 if i+1<len(states) else back
        lines+=[f'  · exact ⟨r{j}, {member(j)}, link{i}⟩']
    lines+=['#print axioms result','end '+name,'']
    return name,'\n'.join(lines).encode('utf8')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    args.directory.mkdir(exist_ok=True,parents=True)
    result={}
    for d in (3,11):
        for i in (1,2,3):
            name,data=module(d,i)
            (args.directory/f'{name}.lean').write_bytes(data)
            result[name]=sha256(data).hexdigest()
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
