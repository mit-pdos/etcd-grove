/- Public facts about the snapshot byte stream. The backend keeps the pipe
resources and the proof of its reader and writer operations private. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

variable [GooseExts]

/-- The promise on the offered bytes once they reach the reserved length. -/
abbrev image (D : Data) (T : Nat) (bs : List w8) : Prop :=
  boltImage bs D ∧ boltImageLe bs T

/-- The handler adds to sent and subtracts it from total without overflow. At loop exit
the bytes form the promised image, even on a short final read. -/
theorem sent_step (D : Data) (T size : Nat) (bs ys : List w8) (total sent n : w64)
    (htotal : sint.Z total = size) (hsent : sint.Z sent = bs.length) (hn : sint.Z n = ys.length)
    (hbound : bs.length + ys.length ≤ size) (himage : size ≤ bs.length + ys.length → image D T (bs ++ ys)) :
    sint.Z (sent + n) = (bs ++ ys).length ∧
      sint.Z (total - (sent + n)) = ((size - (bs ++ ys).length : Nat) : Int) ∧
      (sint.Z (total - (sent + n)) ≤ 0 → image D T (bs ++ ys)) := by
  have hsum : sint.Z (sent + n) = (bs ++ ys).length := by
    rw [List.length_append]; word
  have hleft : sint.Z (total - (sent + n)) = ((size - (bs ++ ys).length : Nat) : Int) := by
    rw [List.length_append] at hsum ⊢
    word
  refine ⟨hsum, hleft, fun h => himage ?_⟩
  rw [List.length_append] at hleft
  omega
