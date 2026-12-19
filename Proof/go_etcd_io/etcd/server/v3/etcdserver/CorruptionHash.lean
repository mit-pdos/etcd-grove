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

/-- Compare the first local hash with a peer's answer and obtain one
prefix for the subsequent read barrier. The hash, header and compaction
observations can come from different committed prefixes. The members
share the starting index, chain and history, not local ghost names. -/
theorem peer_comparison (γ : ServerRaftNames) (localK peerK : KVNames)
    (L A B C : List EntryModel) (header compact localCompact rev : Int) (x y : w32)
    (hi : peerK.c0 = localK.c0) (hc : peerK.ch0 = localK.ch0)
    (hl : peerK.log0 = localK.log0)
    (hb : mvcc.LogB (kvModel localK L)) (hb' : mvcc.LogB (kvModel peerK A))
    (hlo : -1 ≤ compact) (hcr : compact ≤ rev)
    (hr : rev < (kvModel localK L).length) (hr' : rev < (kvModel peerK A).length)
    (hx : x = mvcc.hashOfLog (kvModel localK L) localCompact rev)
    (hy : y = mvcc.hashOfLog (kvModel peerK A) compact rev)
    (hheader : header < (kvModel peerK B).length)
    (hcompact : compact ≤ crevOf peerK C) :
    srvRLogLb (GF := GF) γ L ∗ srvRLogLb γ A ∗ srvRLogLb γ B ∗ srvRLogLb γ C ⊢
      ⌜compact = localCompact → y = x⌝ ∗
      ∃ P, srvRLogLb γ P ∗
        ⌜header < (kvModel localK P).length ∧ compact ≤ crevOf localK P⌝ := by
  have he (D : List EntryModel) : kvModel peerK D = kvModel localK D := by
    unfold kvModel kvFold
    rw [hi, hc, hl]
  rw [he] at hb' hr' hy hheader
  unfold crevOf at hcompact
  rw [hi, hc] at hcompact
  iintro ⟨#HL, #HA, #HB, #HC⟩
  isplitr
  · by_cases h : compact = localCompact
    · subst localCompact
      icases hash_eq_of_committed γ localK A L compact rev y x hb' hb hlo hcr hr' hr hy hx $$
        [HA HL] with %heq
      · iframe HA HL
      ipureintro; exact fun _ => heq
    · ipureintro; exact fun h' => (h h').elim
  · iapply peer_bounds_join γ localK B C header compact hheader hcompact
    iframe HB HC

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

/-- A read barrier orders a peer's observations before an applied state.
The counter and the KV state may be from different entries, provided
the state already includes the published index. In particular a compaction
can advance the second bound without changing the length of the KV log.
The comparison preserves the caller's linear state. -/
theorem peer_bounds_at_state (γr : ReadNames) (P A : List EntryModel)
    (header compact current floor : w64) (x : apply.ApplyKV) (q : Qp) (n : Nat)
    (hr : sint.Z header < (kvModel γr.kv P).length) (hc : sint.Z compact ≤ crevOf γr.kv P)
    (hn : (n : Int) ≤ uint.Z γr.raft.ai0 + A.length)
    (hcurrent : sint.Z current = (x.log.length : Int) - 1)
    (hfloor : sint.Z floor = x.crev) :
    appliedPrefixLb (GF := GF) γr P ∗ monoNatAuthOwn γr.applied q n ∗
      kvApplied γr.raft γr.kv A x ⊢
      monoNatAuthOwn γr.applied q n ∗ kvApplied γr.raft γr.kv A x ∗
        ⌜sint.Z header ≤ sint.Z current ∧ sint.Z compact ≤ sint.Z floor⌝ := by
  iintro ⟨#HP, Hn, Hkv⟩
  iunfold appliedPrefixLb at HP
  icases HP with ⟨#HPl, %i, #Hi, %hi⟩
  iunfold appliedAtLeast at Hi
  ihave %hle := monoNatLbOwn_valid γr.applied _ _ _ $$ Hn Hi
  have hpa : P.length ≤ A.length := by
    have hl := hle.2
    have hh : (uint.nat i : Int) = uint.Z i := by word
    omega
  iunfold kvApplied at Hkv
  icases Hkv with ⟨Hkl, %hst⟩
  iunfold kvAppliedL at Hkl
  icases Hkl with ⟨#HA, Hown, Hcert, %hlog⟩
  icases bounds_of_applied γr.raft γr.kv P A _ _ hpa hr hc $$ [HPl HA] with %hb
  · iframe HPl HA
  iframe Hn
  isplitl [Hown Hcert]
  · iunfold kvApplied
    iunfold kvAppliedL
    iframe HA Hown Hcert
    ipureintro; exact ⟨hlog, hst⟩
  ipureintro
  rw [hcurrent, hfloor, hlog, hst.2]
  exact ⟨by omega, hb.2⟩

/-- Collect the two inequalities for the whole peer loop at the second
HashByRev(0). The prefixes come from a single appliedPrefixLb_of_reads.
After the sample, the loop uses only pure facts, so it does not need
the applied counter or the KV state again. -/
theorem peer_bounds_at_sample (γr : ReadNames)
    (peers : List (List EntryModel × w64 × w64)) (A : List EntryModel)
    (current floor : w64) (x : apply.ApplyKV) (q : Qp) (n : Nat)
    (hok : ∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧
      sint.Z t.2.2 ≤ crevOf γr.kv t.1)
    (hn : (n : Int) ≤ uint.Z γr.raft.ai0 + A.length)
    (hcurrent : sint.Z current = (x.log.length : Int) - 1)
    (hfloor : sint.Z floor = x.crev) :
    ([∗list] P ∈ peers.map Prod.fst, appliedPrefixLb (GF := GF) γr P) ∗
      monoNatAuthOwn γr.applied q n ∗ kvApplied γr.raft γr.kv A x ⊢
      monoNatAuthOwn γr.applied q n ∗ kvApplied γr.raft γr.kv A x ∗
        ⌜∀ t ∈ peers, sint.Z t.2.1 ≤ sint.Z current ∧ sint.Z t.2.2 ≤ sint.Z floor⌝ := by
  induction peers with
  | nil =>
    iintro ⟨-, Hn, Hkv⟩
    iframe Hn Hkv
    ipureintro; simp
  | cons t ts ih =>
    rw [List.map_cons]
    iintro ⟨⟨#HP, #HPs⟩, Hn, Hkv⟩
    obtain ⟨hr, hc⟩ := hok t List.mem_cons_self
    icases peer_bounds_at_state γr t.1 A t.2.1 t.2.2 current floor x q n hr hc hn
      hcurrent hfloor $$ [HP Hn Hkv] with ⟨Hn, Hkv, %ht⟩
    · iframe HP Hn Hkv
    icases ih (fun u hu => hok u (List.mem_cons_of_mem _ hu)) $$ [HPs Hn Hkv]
      with ⟨Hn, Hkv, %hts⟩
    · iframe HPs Hn Hkv
    iframe Hn Hkv
    ipureintro
    exact List.forall_mem_cons.mpr ⟨ht, hts⟩

end CorruptionCheck

end EtcdGrove
end Perennial

end
