/-
  neg_10_noncommuting_writes_record.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim: interfering writes (write1 clobbers var 0) satisfy distinct-write commutativity.
-/
import FuseCert

open FuseCert

def clobberRW : RWInterface (Bool × Bool) 2 where
  init := (false, false)
  read s i :=
    match i with
    | ⟨0, _⟩ => s.1
    | ⟨1, _⟩ => s.2
  write s i b :=
    match i with
    | ⟨0, _⟩ => (b, s.2)
    | ⟨1, _⟩ => (false, b)

theorem neg_10_false_noncommuting_writes :
    clobberRW.read (clobberRW.write (clobberRW.write clobberRW.init ⟨0, by decide⟩ true) ⟨1, by decide⟩ true) ⟨0, by decide⟩ =
    clobberRW.read (clobberRW.write (clobberRW.write clobberRW.init ⟨1, by decide⟩ true) ⟨0, by decide⟩ true) ⟨0, by decide⟩ := by
  decide
