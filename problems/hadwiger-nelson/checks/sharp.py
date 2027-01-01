"""Emit a Fin 420 example checked by the Lean kernel, indexed by discovery order."""
from collections import deque
from orbit import triangles, rotations, certificate


def tables():
    certificate()
    left={(x,y):z for f in triangles() for x,y,z in rotations(f)}
    def rot(e):
        a,b=e
        return a,left[b,a]
    def flip(e):
        return e[::-1]
    start=min(left)
    order={start:0}
    parent={start:0}
    todo=deque([start])
    while todo:
        e=todo.popleft()
        for a in (rot(e),flip(e)):
            if a not in order:
                order[a]=len(order)
                parent[a]=order[e]
                todo.append(a)
    return [[order[rot(e)] for e in order],
            [order[flip(e)] for e in order],
            [parent[e] for e in order]]


def emit():
    print('''import Darts

/- The tables come from checks/sharp.py. Lean needs only the three tables,
   checks the local relations on every dart, and checks that a path from
   dart 0 reaches each dart via a strictly earlier parent. -/
namespace PlaneSix.Sharp
open Function

private abbrev Dart := Fin 420

private def readEntry (table : List (List Nat)) (i : Dart) : Dart :=
  let z := (table.getD (i.val / 20) []).getD (i.val % 20) 0
  ⟨z % 420, Nat.mod_lt _ (by decide)⟩
''')
    for name,data in zip(['turn','cross','parent'],tables()):
        print('private def '+name+' : Dart → Dart := readEntry [')
        for j in range(0,420,20):
            print('  ['+', '.join(map(str,data[j:j+20]))+('],' if j<400 else ']]'))
        print()
    print('''set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem check : ∀ i : Dart,
    turn^[10] i=i ∧ cross (cross i)=i ∧ (turn ∘ cross)^[3] i=i ∧
    (turn^[5] i=i ∨ turn^[5] (cross i)=cross i) ∧
    (i=0 ∨ ((parent i).val < i.val ∧ (i=turn (parent i) ∨ i=cross (parent i)))) := by
  decide +kernel

private theorem reaches (i : Dart) :
    Relation.ReflTransGen (fun a b => b=turn a ∨ b=cross a) 0 i := by
  rcases (check i).2.2.2.2 with eq | ⟨lt,e⟩
  · rw [eq]
  · exact (reaches (parent i)).tail e
termination_by i.val

/-- A transitive pair attaining the bound of 420 darts. -/
theorem sharp : ∃ r s : Fin 420 → Fin 420,
    (∀ x, r^[10] x=x) ∧ Involutive s ∧ (∀ x, (r ∘ s)^[3] x=x) ∧
    (∀ x, r^[5] x=x ∨ r^[5] (s x)=s x) ∧ PlaneSix.Darts.Connected r s 0 :=
  ⟨turn,cross,fun x => (check x).1,fun x => (check x).2.1,
    fun x => (check x).2.2.1,fun x => (check x).2.2.2.1,reaches⟩

end PlaneSix.Sharp''')


if __name__ == '__main__':
    emit()
