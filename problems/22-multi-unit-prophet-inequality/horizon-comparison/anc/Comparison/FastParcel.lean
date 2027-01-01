import Comparison.FastLine
import Comparison.Parcel

/-! Avoid full quadratic tests away from possible minima. The scan
and the reference checker accept exactly the same inputs. -/
namespace Prophet58.Encounter.Wait.Integer

def fastTicket (a : Ticket) (g : Grid) (t root scale : ℤ) (U V : List Block) : Bool :=
  a.l.good g t root && a.r.good g t root &&
  g.honor a.amount a.rebate a.roots &&
  scan (billRay a.parent a.l.u a.r.u 1 a.amount) U &&
  scan (billRay a.parent a.l.d a.r.d 1 ⟨0,0,0⟩) U &&
  scan (raiseBlock scale (billRay a.parent a.l.v a.r.v g.P (reverse a.rebate))) V

def fastStripe (g : Grid) (t b z scale : ℤ) (U V : List Block) (ts : List Ticket) :=
  chain g.Y 0 0 U && chain g.Y 0 0 (ts.map Ticket.parent) &&
  U.all (tall b) &&
  ts.all fun q => fastTicket q g t z scale U V && U.any (fun c => inside c q.parent)

def fastParcel (a : Parcel) (g : Grid) (q fee t B : ℤ) (X L R : List Block) :=
  decide (0 < q) && chain g.Y 0 0 L && chain g.Y 0 0 R && chain g.Y 0 (-(q*fee)) a.wall &&
  sync g q fee X a.wall L R &&
  fastStripe g t B a.root q X a.wall a.cuts

theorem fastParcel.correct (a : Parcel) (g : Grid) (q fee t B : ℤ) (X L R : List Block) :
    fastParcel a g q fee t B X L R = true ↔ a.good g q fee t B X L R = true := by
  simp only [fastParcel,Parcel.good,fastStripe,stripe,List.all_eq_true,Bool.and_eq_true,
    fastTicket,Ticket.valid,scan.correct]

#print axioms fastParcel.correct
end Prophet58.Encounter.Wait.Integer
