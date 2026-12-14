/-
Lean-first. (2026-12-14, the lease-primary claim's handoff, coordinator-E #84 7703922381) **The claim number of the
claim key's bytes, and the one the hook keys of a backend see**, moved down from `CindexBackend.lean` unchanged, so
that the apply package's lease-primary contract (`apply.cPreLP`) can name them.
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Model2

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.storage backend

/-- (claim tie step 4, ledger 2026-12-08; moved here from `ClaimKeyTie.lean` so that the batch lock's resource can
name it) **The claim number of the claim key's stored bytes** (`UnsafeReadLeasePrimaryClaim`'s decoding): the first 8
bytes big-endian of a 16-byte value, else `0` (no value, or not 16 bytes: `ok` false). -/
def claimNum : Option GoString → w64
  | some bs => if bs.length = 16 then beToU64 (bs.take 8) else W64 0
  | none => W64 0

/-- The claim `UnsafeUpdateLeasePrimaryClaim` writes decodes to its number. -/
theorem claimNum_enc (n m : w64) : claimNum (some (u64Be n ++ u64Be m)) = n := by
  have h1 : (u64Be n ++ u64Be m).length = 16 := by simp [u64Be_length]
  have h2 : (u64Be n ++ u64Be m).take 8 = u64Be n := by
    rw [List.take_append_of_le_length (by simp [u64Be_length])]
    exact List.take_of_length_le (by simp [u64Be_length])
  simp only [claimNum, h1, ↓reduceIte, h2, beToU64_u64Be]

/-- (claim tie step 4, ledger 2026-12-08) **The claim number the hook keys of `P` see in `S`**: `claimNum` of the
lease-primary claim key's bytes when it is one of `P`'s hook keys (`KBReal.P`'s since A2a, `claimOfP_hk`), else `0`.
Stated over `hkData` so that the batch lock's claim row follows the lock's data with no premise on `P`
(`claimOfP_of_hkData`). -/
def claimOfP (P : BParams) (S : Data) : w64 :=
  claimNum ((hkData P S).lookup (schema.metaName, schema.leasePrimaryClaimKeyBytes))

/-- (2026-12-14) **`S` with the claim key's bytes replaced by `v`** (`UnsafeUpdateLeasePrimaryClaim`'s put into
`Meta`). -/
def claimPutS (S : Data) (v : GoString) : Data :=
  S.insert schema.metaName ((bktOf S schema.metaName).insert schema.leasePrimaryClaimKeyBytes v)

end EtcdGrove
end Perennial
