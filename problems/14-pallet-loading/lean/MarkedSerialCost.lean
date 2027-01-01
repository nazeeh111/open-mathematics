import MarkedSerial

/-! Exact payload lengths from the typed sweep counts. -/
namespace PalletLoading.Marked.Serial
open List

variable {a b d H q t : ℕ} {r p : Row} {rs : List Row} {xs ys : Origins}

def here (send : Bool) (r : Record) :=
  r.before.length + r.after.length + send.toNat + 2*r.history.length

theorem records_length {p r : View} {u v : Record} {send : Bool}
    (hu : Writable d send p r u) (hv : Writable d send p r v) :
    (putRecords d send u v).length = (here send u + here send v)*d := by
  simp only [putRecords,length_append,putAll_length,putLog_length hu.logFit,
    putLog_length hv.logFit,here]
  ring

theorem fields_cons (r : Record) (rs : List Record) (q : ℕ) :
    integerFields q (r::rs) =
    here (sendLog q (needed r.marked rs)) r + integerFields q rs := by
  unfold integerFields here
  by_cases e : q = 0
  · simp [rankFields,pairs,e,sendLog]
    omega
  · cases h : needed r.marked rs <;> simp [rankFields,pairs,e,sendLog,events,cost,h] <;>
      omega

def fields (a b q : ℕ) (p : Row) (rs : List Row) :=
  integerFields q (encode a b p.primary (rs.map Row.primary)) +
  integerFields q (encode b a p.secondary (rs.map Row.secondary))

theorem stream_length (pa : 0 < a) (pb : 0 < b)
    (da : a < 2^d) (db : b < 2^d) (dh : H < 2^d)
    (hp : Ready a b d (H/(a*b)) p)
    (okA : Consistent a b xs t (rs.map Row.primary))
    (okB : Consistent b a ys t (rs.map Row.secondary))
    (bound : boundedHeight a b H rs) :
    let q := H/(a*b)
    (stream a b d q p rs).length =
      fields a b q p rs * d + bits (rs.map (header a b)) := by
  have dq := lt_of_le_of_lt (Nat.div_le_self H (a*b)) dh
  induction rs generalizing t p with
  | nil => simp [stream,fields,encode,integerFields,rankFields,events,pairs,bits]
  | cons r rs ih =>
    rw [map_cons,Consistent] at okA okB
    obtain ⟨fa,ta⟩ := okA
    obtain ⟨fb,tb⟩ := okB
    obtain ⟨one,more⟩ : height a b r.primary.pieces ≤ H ∧ boundedHeight a b H rs := by
      simpa [boundedHeight] using bound
    have hr := ready (r:=r) pa pb dh one (fa.valid pb) (fb.valid pa)
    specialize ih hr ta tb more
    let k := cache (view a b r) (rs.map (view a b))
    have recLen := records_length (first_note pb db dq hp hr k)
      (second_note pa da dq hp hr k)
    dsimp only at ih ⊢
    rw [stream,encoded,length_append,length_append,recLen,ih,map_cons,bits]
    have sameA : ∀ y : Bool, (note a b p.primary r.primary y).marked = r.primary.marked :=
      fun _ => rfl
    have sameB : ∀ y : Bool, (note b a p.secondary r.secondary y).marked = r.secondary.marked :=
      fun _ => rfl
    unfold fields
    simp only [map_cons,encode,fields_cons,sameA,sameB,← cache_first,← cache_second]
    unfold k
    ring

def charge (d q m k H a : ℕ) :=
  (4*k + (if q = 0 then 0 else 2*(m+2*k)*(1+q)))*d + m*(H/a)

theorem stream_bound (pa : 0 < a) (ab : a ≤ b)
    (db : b < 2^d) (dh : H < 2^d)
    (ok : Uniform a b xs ys rs) (bound : boundedHeight a b H rs) :
    let q := H/(a*b)
    let k := vacancies a b (rs.map Row.primary)
    let m := marks (rs.map Row.primary)
    (stream a b d q sentinel rs).length ≤ charge d q m k H a := by
  have pb := pa.trans_le ab
  have c := stream_length pa pb (ab.trans_lt db) db dh (start_ready _ _ _ _) ok.1 ok.2 bound
  dsimp only at c ⊢
  rw [c]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (pair_fields pa pb ok bound))
    (orientation_count pa ab bound)

end PalletLoading.Marked.Serial
