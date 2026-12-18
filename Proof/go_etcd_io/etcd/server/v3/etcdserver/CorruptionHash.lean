/- The comparisons in etcdserver/corrupt.go. A hash refers to the requested
revision. The separately sampled response header need not be that revision.
These facts use only the committed prefixes, independent of the HTTP codec. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedPrefix
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

namespace CorruptionCheck

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Either side can be the longer log. The same argument covers freshly
computed hashes and stored ones once normalized by mvcc.storedFresh_holds. -/
theorem hash_eq_of_comparable (L M : mvcc.Log) (c r : Int)
    (hp : L <+: M ∨ M <+: L) (hb : mvcc.LogB L) (hb' : mvcc.LogB M)
    (hc : -1 ≤ c) (hcr : c ≤ r) (hl : r < L.length) (hm : r < M.length) :
    mvcc.hashOfLog L c r = mvcc.hashOfLog M c r := by
  rcases hp with ⟨D, rfl⟩ | ⟨D, rfl⟩
  · exact (mvcc.hashPrefix_holds L D c r hb' hc hcr hl).symm
  · exact mvcc.hashPrefix_holds M D c r hb hc hcr hm

/-- Equal revision and compaction revision exclude the mismatch branch in
InitialCheck, the local recheck and peer comparison in PeriodicCheck, and
the insertion of a second key in checkPeerHashes. -/
theorem hash_eq_of_committed (γ : ServerRaftNames) (γk : KVNames)
    (A B : List EntryModel) (c r : Int) (x y : w32)
    (ha : mvcc.LogB (kvModel γk A)) (hb : mvcc.LogB (kvModel γk B))
    (hc : -1 ≤ c) (hcr : c ≤ r)
    (hra : r < (kvModel γk A).length) (hrb : r < (kvModel γk B).length)
    (hx : x = mvcc.hashOfLog (kvModel γk A) c r)
    (hy : y = mvcc.hashOfLog (kvModel γk B) c r) :
    srvRLogLb (GF := GF) γ A ∗ srvRLogLb γ B ⊢ ⌜x = y⌝ := by
  iintro ⟨#HA, #HB⟩
  icases srvRLogLb_prefix γ A B $$ [HA HB] with %hp
  · iframe HA HB
  ipureintro
  rw [hx, hy]
  exact hash_eq_of_comparable _ _ c r
    (hp.imp (kvModel_prefix γk A B) (kvModel_prefix γk B A)) ha hb hc hcr hra hrb

/-- A cached response can sample its header and its stored compact
revision at different times. Join the two committed witnesses before
asking for the barrier. Neither observation needs to cover the other. -/
theorem peer_bounds_join (γ : ServerRaftNames) (γk : KVNames)
    (A B : List EntryModel) (header compact : Int)
    (hr : header < (kvModel γk A).length) (hc : compact ≤ crevOf γk B) :
    srvRLogLb (GF := GF) γ A ∗ srvRLogLb γ B ⊢
      ∃ P, srvRLogLb γ P ∗
        ⌜header < (kvModel γk P).length ∧ compact ≤ crevOf γk P⌝ := by
  iintro ⟨#HA, #HB⟩
  icases srvRLogLb_prefix γ A B $$ [HA HB] with %hp
  · iframe HA HB
  rcases hp with hp | hp
  · iexists B
    iframe HB
    ipureintro
    have := (kvModel_prefix γk A B hp).length_le
    exact ⟨by omega, hc⟩
  · iexists A
    iframe HA
    ipureintro
    exact ⟨hr, Int.le_trans hc (crevOf_mono γk B A hp)⟩

/-- A successful read barrier covers each observed prefix. A committed
prefix whose applied index has been reached is a prefix of the applied
log. The order is on Raft entries, since compaction can leave the KV log
unchanged. -/
theorem bounds_of_applied (γ : ServerRaftNames) (γk : KVNames)
    (P A : List EntryModel) (header compact : Int)
    (hi : P.length ≤ A.length)
    (hr : header < (kvModel γk P).length) (hc : compact ≤ crevOf γk P) :
    srvRLogLb (GF := GF) γ P ∗ srvRLogLb γ A ⊢
      ⌜header < (kvModel γk A).length ∧ compact ≤ crevOf γk A⌝ := by
  iintro ⟨#HP, #HA⟩
  icases srvRLogLb_prefix γ P A $$ [HP HA] with %hp
  · iframe HP HA
  ipureintro
  have h : P <+: A := by
    rcases hp with h | h
    · exact h
    · have he := h.eq_of_length_le hi
      rw [he]; exact List.prefix_refl _
  have hl := (kvModel_prefix γk P A h).length_le
  exact ⟨by omega, Int.le_trans hc (crevOf_mono γk P A h)⟩

/-- Apply to each successful peer after appliedPrefixLb_of_reads. The
header and compact revision can be observed at different times. Here P
is any committed prefix covering both observations. The result gives
the actual local log lower bound and a bound at the same applied index
for the compaction floor. It does not assume the hash's requested
revision equals the header. -/
theorem peer_bounds_after_read (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (P : List EntryModel) (header compact : Int)
    (hr : header < (kvModel γr.kv P).length) (hc : compact ≤ crevOf γr.kv P) :
    ⊢ srvAppliedInv s E γr -∗ appliedPrefixLb γr P ={⊤}=∗
      ∃ (a : w64) (A : List EntryModel), appliedLogAt γr a (kvModel γr.kv A) ∗ srvRLogLb γr.raft A ∗
        srvApi.kvLogLb E.γs (kvModel γr.kv A) ∗
        ⌜uint.Z a = uint.Z γr.raft.ai0 + A.length ∧
          header < (kvModel γr.kv A).length ∧ compact ≤ crevOf γr.kv A⌝ := by
  iintro #Hinv #HP
  iunfold appliedPrefixLb at HP
  icases HP with ⟨#HPl, %i, #Hi, %hi⟩
  imod readIndexOk_log s E γr i $$ Hinv [Hi] with ⟨%a, %L, %hia, #HL, #Hlb⟩
  · iunfold readIndexOk
    iexists i
    iframe Hi
    ipureintro; omega
  imod appliedLogAt_kvLogAt s E γr a L $$ Hinv HL with #HA
  iunfold kvLogAt at HA
  icases HA with ⟨%A, #HAl, %ha, %hL⟩
  subst L
  icases bounds_of_applied γr.raft γr.kv P A header compact (by omega) hr hc $$
    [HPl HAl] with %hb
  · iframe HPl HAl
  imodintro
  iexists a, A
  iframe HL HAl Hlb
  ipureintro; exact ⟨ha, hb⟩

end CorruptionCheck

end EtcdGrove
end Perennial

end
