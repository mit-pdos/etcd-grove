/-
Pure facts of `verifyEnv` and `SetFlagsFromEnv`. Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs
public import Perennial.Proof.strings.SplitNDefs

@[expose] public section

namespace Perennial
namespace EtcdGrove

namespace flags

/-- `strings.SplitN(s, "=", 2)` has a first field. -/
theorem splitN_cons (s : GoString) : ∃ k r, _root_.Perennial.strings.splitN s go!"=" 2 = k :: r := by
  have h := _root_.Perennial.strings.splitN_pos s go!"=" (by decide) 2 (by decide)
  have hne := _root_.Perennial.strings.split_ne_nil s go!"="
  rw [show ((2 : Nat) : Int) = 2 from rfl] at h
  cases hs : _root_.Perennial.strings.split s go!"=" with
  | nil => exact absurd hs hne
  | cons k r =>
    rw [h, hs]
    split
    · exact ⟨k, r, rfl⟩
    · exact ⟨k, _, rfl⟩

end flags

end EtcdGrove
end Perennial
