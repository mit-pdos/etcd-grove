/- A hash at a member is a hash of a committed prefix of the common
history. The header can be sampled separately. It is not a hash index. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionHash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.HistoryModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintWire

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode etcd_dist

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

section global
variable [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- The digest uses the sampled log. An independent prefix bounds
the compact revision since a compact need not advance the log. -/
def hashAnswerOk (γ : ServerRaftNames) (γk : KVNames) (r c : w64) (x : w32) : IProp GF :=
  iprop(∃ A B : List EntryModel, srvRLogLb γ A ∗ srvRLogLb γ B ∗
    ⌜mvcc.LogB (kvModel γk A) ∧ -1 ≤ sint.Z c ∧ sint.Z c ≤ sint.Z r ∧
      sint.Z r < (kvModel γk A).length ∧ sint.Z c ≤ crevOf γk B ∧
      x = mvcc.hashOfLog (kvModel γk A) (sint.Z c) (sint.Z r)⌝)

instance hashAnswerOk_persistent (γ : ServerRaftNames) (γk : KVNames) (r c : w64) (x : w32) :
    Persistent (hashAnswerOk (GF := GF) γ γk r c x) := by
  unfold hashAnswerOk
  infer_instance

end global

variable [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

omit sem raftAsm in
/-- The local storage registry may differ. The Raft prefix, start index,
and the three fields used by the KV fold must agree with the history. -/
theorem hashAnswerOk_of_prefixes (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A B : List EntryModel) (r c : w64) (x : w32)
    (hb : mvcc.LogB (kvModel γr.kv A))
    (hc : -1 ≤ sint.Z c) (hcr : sint.Z c ≤ sint.Z r)
    (hr : sint.Z r < (kvModel γr.kv A).length) (hf : sint.Z c ≤ crevOf γr.kv B)
    (hx : x = mvcc.hashOfLog (kvModel γr.kv A) (sint.Z c) (sint.Z r)) :
    srvRLogLb (GF := GF) γr.raft A ∗ srvRLogLb γr.raft B ⊢ hashAnswerOk γ γk r c x := by
  obtain ⟨hg, hc0, hch, hlog⟩ := hm
  iintro ⟨#HA, #HB⟩
  iunfold hashAnswerOk
  iexists A, B
  isplitr
  · rw [← hg]
    iExactEq HA; rfl
  isplitr
  · rw [← hg]
    iExactEq HB; rfl
  ipureintro
  rw [← kvModel_congr γk γr.kv hc0 hch hlog]
  unfold crevOf at hf
  rw [hc0, hch] at hf
  exact ⟨hb, hc, hcr, hr, hf, hx⟩

omit sem raftAsm in
theorem hashAnswerOk_of_member (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A : List EntryModel) (r c : w64) (x : w32)
    (hb : mvcc.LogB (kvModel γr.kv A))
    (hc : -1 ≤ sint.Z c) (hcr : sint.Z c ≤ sint.Z r)
    (hr : sint.Z r < (kvModel γr.kv A).length) (hf : sint.Z c ≤ crevOf γr.kv A)
    (hx : x = mvcc.hashOfLog (kvModel γr.kv A) (sint.Z c) (sint.Z r)) :
    srvRLogLb (GF := GF) γr.raft A ⊢ hashAnswerOk γ γk r c x := by
  iintro #HA
  iapply hashAnswerOk_of_prefixes γ γk γr hm A A r c x hb hc hcr hr hf hx
  isplit <;> iexact HA

omit sem raftAsm in
/-- At the KV sample, retain the apply thread's resources and publish only
the persistent certificate. This uses the answer bounds of row 5, including
the cached case where the compact revision may be below the current floor. -/
theorem hashAnswerOk_of_applied (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A : List EntryModel) (st : apply.ApplyKV)
    (r c : w64) (x : w32) (hb : mvcc.LogB st.log)
    (hc : -1 ≤ sint.Z c) (hcr : sint.Z c ≤ sint.Z r)
    (hr : sint.Z r < st.log.length) (hf : sint.Z c ≤ st.crev)
    (hx : x = mvcc.hashOfLog st.log (sint.Z c) (sint.Z r)) :
    kvApplied (GF := GF) γr.raft γr.kv A st ⊢
      kvApplied γr.raft γr.kv A st ∗ hashAnswerOk γ γk r c x := by
  iintro Hkv
  iunfold kvApplied at Hkv
  icases Hkv with ⟨Hkl, %hst⟩
  iunfold kvAppliedL at Hkl
  icases Hkl with ⟨#HA, Hown, Hcert, %hlog⟩
  isplitl [Hown Hcert]
  · iunfold kvApplied
    iunfold kvAppliedL
    iframe HA Hown Hcert
    ipureintro; exact ⟨hlog, hst⟩
  rw [hlog] at hb hr hx
  rw [hst.2] at hf
  iapply hashAnswerOk_of_member γ γk γr hm A r c x hb hc hcr hr hf hx
  iexact HA

/-- A cached answer's header and hash evidence may come from two samples.
A single prefix covering both suffices for the peer read barrier. -/
theorem hashAnswerOk_peer_bounds (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) (header r c : w64) (x : w32)
    (hh : sint.Z header < (kvModel γk A).length) :
    srvRLogLb (GF := GF) γ A ∗ hashAnswerOk γ γk r c x ⊢
      ∃ P, srvRLogLb γ P ∗
        ⌜sint.Z header < (kvModel γk P).length ∧ sint.Z c ≤ crevOf γk P⌝ := by
  iintro ⟨#HA, #Hanswer⟩
  iunfold hashAnswerOk at Hanswer
  icases Hanswer with ⟨%L, %B, -, #HB, %hB⟩
  obtain ⟨-, -, -, -, hf, -⟩ := hB
  iapply peer_bounds_join γ γk A B _ _ hh hf
  iframe HA HB

theorem hashAnswerOk_agree (γ : ServerRaftNames) (γk : KVNames) (r c : w64) (x y : w32) :
    hashAnswerOk (GF := GF) γ γk r c x ∗ hashAnswerOk γ γk r c y ⊢ ⌜x = y⌝ := by
  iintro ⟨#Hx, #Hy⟩
  iunfold hashAnswerOk at Hx Hy
  icases Hx with ⟨%A, %C, #HA, -, %ha⟩
  icases Hy with ⟨%B, %D, #HB, -, %hb⟩
  obtain ⟨hA, hc, hcr, hrA, -, hx⟩ := ha
  obtain ⟨hB, -, -, hrB, -, hy⟩ := hb
  iapply hash_eq_of_committed γ γk A B _ _ x y hA hB hc hcr hrA hrB hx hy
  iframe HA HB

/-- The law consumed by the Maintenance client and the checker. -/
theorem maintHashAgree_holds (γ : ServerRaftNames) (γk : KVNames) :
    ⊢ maintHashAgree (hashAnswerOk (GF := GF) γ γk) := by
  iunfold maintHashAgree
  iintro !> %r %c %x %y #Hx #Hy
  iapply hashAnswerOk_agree γ γk r c x y
  iframe Hx Hy

end Perennial.EtcdGrove.CorruptionCheck
