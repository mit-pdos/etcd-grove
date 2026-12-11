/-
**The keys bound of a time-to-live answer** (lease timing S5 stage B, #90, 2026-12-07; the fork's
`lease-fix4`, etcd `5735cd0eb`, ledger 2026-12-07): `leaseTimeToLiveAsPrimary` lists keys only while their
lengths plus 16 bytes each stay at most `leaseTTLKeysMaxBytes = 1 << 40` (`leaseTTLKeyFits`), so that
leasehttp's answer encodes below `proto.Marshal`'s `2 ^ 48`. `ttlKeysSmall` is that bound; `bytesRepSize_le`
bounds the keys' encoding by it. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The keys' length as `leaseTimeToLiveAsPrimary` counts it** (its `n`): their lengths plus 16 bytes
each. -/
def ttlKeysLen (kss : List (List w8)) : Nat := (kss.map (fun k => k.length + 16)).sum

/-- **The keys of a time-to-live answer fit** (`leaseTTLKeyFits`'s guard): `ttlKeysLen` at most `2 ^ 40`. -/
def ttlKeysSmall (kss : List (List w8)) : Prop := ttlKeysLen kss ≤ 2 ^ 40

theorem ttlKeysLen_nil : ttlKeysLen [] = 0 := by
  unfold ttlKeysLen; simp

theorem ttlKeysLen_snoc (kss : List (List w8)) (k : List w8) :
    ttlKeysLen (kss ++ [k]) = ttlKeysLen kss + k.length + 16 := by
  unfold ttlKeysLen
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil]
  omega

theorem ttlKeysSmall_nil : ttlKeysSmall [] := by
  unfold ttlKeysSmall; rw [ttlKeysLen_nil]; omega

/-- **The keys' encoding is within the bound** (each key's record: a one-byte tag, at most six bytes of
length, its bytes). -/
theorem ttlKeys_bytesRepSize_le : ∀ kss : List (List w8), ttlKeysSmall kss →
    EtcdPb.bytesRepSize kss ≤ ttlKeysLen kss
  | [] => by intro _; simp [EtcdPb.bytesRepSize, ttlKeysLen]
  | k :: ks => by
    intro h
    unfold ttlKeysSmall ttlKeysLen at h
    simp only [List.map_cons, List.sum_cons] at h
    have ih := ttlKeys_bytesRepSize_le ks (by unfold ttlKeysSmall ttlKeysLen; omega)
    unfold ttlKeysLen at ih ⊢
    have hk : varintSize k.length ≤ 5 + 1 := varintSize_le_of_lt128 5 k.length
      (by rw [show (128 : Nat) ^ (5 + 1) = 4398046511104 from rfl]; omega)
    unfold EtcdPb.bytesRepSize at ih ⊢
    simp only [List.map_cons, List.sum_cons, EtcdPb.bytesRecSize]
    omega

end EtcdGrove
end Perennial
