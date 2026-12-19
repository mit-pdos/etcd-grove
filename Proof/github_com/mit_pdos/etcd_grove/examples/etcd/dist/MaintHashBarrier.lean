/- PeriodicCheck applies one read barrier and one HashByRev(0) after
collecting the peer replies. The published index covers them all. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashSample
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem peer_bounds_at_index (γr : ReadNames) (peers : List (List EntryModel × w64 × w64))
    (a : w64) (A : List EntryModel) (q : Qp)
    (hok : ∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧
      sint.Z t.2.2 ≤ crevOf γr.kv t.1)
    (ha : uint.Z a = uint.Z γr.raft.ai0 + A.length) :
    ([∗list] P ∈ peers.map Prod.fst, appliedPrefixLb (GF := GF) γr P) ∗
      monoNatAuthOwn γr.applied q (uint.nat a) ∗ srvRLogLb γr.raft A ⊢
      monoNatAuthOwn γr.applied q (uint.nat a) ∗
        ⌜∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv A).length ∧ sint.Z t.2.2 ≤ crevOf γr.kv A⌝ := by
  induction peers with
  | nil =>
    iintro ⟨-, Hn, -⟩
    iframe Hn
    ipureintro; simp
  | cons t ts ih =>
    rw [List.map_cons]
    iintro ⟨⟨#HP, #HPs⟩, Hn, #HA⟩
    iunfold appliedPrefixLb at HP
    icases HP with ⟨#HPl, %i, #Hi, %hi⟩
    iunfold appliedAtLeast at Hi
    ihave %hle := monoNatLbOwn_valid γr.applied _ _ _ $$ Hn Hi
    have hpa : t.1.length ≤ A.length := by
      have hl : uint.Z i ≤ uint.Z a := by have := hle.2; word
      omega
    obtain ⟨hr, hc⟩ := hok t List.mem_cons_self
    ihave %ht := bounds_of_applied γr.raft γr.kv t.1 A _ _ hpa hr hc $$ [$HPl $HA]
    icases ih (fun u hu => hok u (List.mem_cons_of_mem _ hu)) $$ [$HPs $Hn $HA]
      with ⟨Hn, %hts⟩
    iframe Hn
    ipureintro; exact List.forall_mem_cons.mpr ⟨ht, hts⟩

variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Read the ghost applied index, which can be ahead of the Go atomic
after snapshot install. The map may also contain a predeposit. The
published witness is for the applied index itself. -/
theorem peer_floors (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (peers : List (List EntryModel × w64 × w64))
    (hok : ∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧
      sint.Z t.2.2 ≤ crevOf γr.kv t.1) :
    srvAppliedInvM s E γr ∗ ([∗list] P ∈ peers.map Prod.fst, appliedPrefixLb γr P) ⊢
    |={⊤}=> ∃ A, srvApi.kvLogLb E.γs (kvModel γr.kv A) ∗ compactFloor E.γ (crevOf γr.kv A) ∗
      ⌜∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv A).length ∧ sint.Z t.2.2 ≤ crevOf γr.kv A⌝ := by
  iintro ⟨#Hinv, #HPs⟩
  ihave #Hi := Hinv
  iunfold srvAppliedInvM at Hi
  iinv Hi with Hbody Hclose
  iunfold srvAppliedBodyM at Hbody
  icases Hbody with ⟨%vat, %a, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  ihave ⟨-, #Hpub⟩ := (kvLogsPubM_iff E γr M a).1 $$ Hkl
  iunfold appliedPubM at Hpub
  icases Hpub with ⟨%A, #HA, %ha, #Hfloor, -⟩
  icases peer_bounds_at_index γr peers a A _ hok ha $$ [$HPs $Hauth $HA] with ⟨Hauth, %hb⟩
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext; iunfold srvAppliedBodyM; iexists vat, a, L, M, p
    iframe Hat Hauth HM Hp HL Hc Hkl Hfl
    ipureintro; exact HMk
  imod appliedLogAt_kvLogAtM s E γr a L $$ Hinv HL with #HatL
  iunfold kvLogAtM at HatL
  icases HatL with ⟨%B, #HB, %hB⟩
  ihave %hp := srvRLogLb_prefix γr.raft A B $$ [$HA $HB]
  have he : B = A := by
    rcases hp with h | h
    · exact (h.eq_of_length_le (by omega)).symm
    · exact h.eq_of_length_le (by omega)
  subst B
  imodintro
  iexists A
  iframe Hfloor
  rw [← hB.2]
  iframe Hc
  ipureintro; rw [hB.2]; exact hb

variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The update to pass to the second HashByRev. It works for any store
witness and permit satisfying the server's usual persistence laws. -/
theorem hashRead_peers (hp : persistent.law (GF := GF))
    (hr : mvccState_reachable.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (hw : envWitOk E)
    (peers : List (List EntryModel × w64 × w64))
    (hok : ∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧
      sint.Z t.2.2 ≤ crevOf γr.kv t.1) :
    srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗ srvAppliedInvM s E γr ∗
      ([∗list] P ∈ peers.map Prod.fst, appliedPrefixLb γr P) ⊢
    |={⊤}=> ∃ A, ⌜∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv A).length ∧
        sint.Z t.2.2 ≤ crevOf γr.kv A⌝ ∗
      srvApi.auRead E.γ (fun σ => iprop(srvApi.kvReadAtG E.Nx E.Cp E.γs (kvModel γr.kv A) σ ∗
        ⌜crevOf γr.kv A ≤ σ.crev⌝)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  iintro ⟨Hk, #Hi, #HPs⟩
  imod peer_floors s E γr peers hok $$ [$Hi $HPs] with ⟨%A, #HL, #Hfloor, %hb⟩
  imodintro
  iexists A
  isplitr
  · ipureintro; exact hb
  iapply hashRead_floor
  iframe Hfloor
  iapply srvApi.au_read E.Nx E.Cp hp hr E.kv E.γ E.γs _ $$ Hk HL

omit [GooseSemantics] go_gctx sem raftAsm srv_sem mvcc_sem in
/-- A successful fresh sample bounds all peer replies using that one
update. The two inequalities refer to different response fields. -/
theorem hashSample_zero_peers (E : apply.AEnv GF) (γr : ReadNames)
    (peers : List (List EntryModel × w64 × w64)) (A : List EntryModel)
    (kh : KeyValueHash) (cur : w64) (err : GoInterface)
    (hb : ∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv A).length ∧
      sint.Z t.2.2 ≤ crevOf γr.kv A) :
    hashSamplePost (fun σ => iprop(srvApi.kvReadAtG E.Nx E.Cp E.γs (kvModel γr.kv A) σ ∗
      ⌜crevOf γr.kv A ≤ σ.crev⌝)) (W64 0) kh cur err ⊢
      ⌜err = GoInterface.nil ∧ ∀ t ∈ peers, sint.Z t.2.1 ≤ sint.Z cur ∧
        sint.Z t.2.2 ≤ sint.Z kh.CompactRevision'⌝ := by
  iintro H
  iunfold hashSamplePost at H
  icases H with ⟨%σ, ⟨Hread, %hfloor⟩, %hs⟩
  iunfold srvApi.kvReadAtG at Hread
  icases Hread with ⟨%hpre, -⟩
  ipureintro
  have he := hs.1 rfl
  obtain ⟨-, -, -, hcur, hcmp⟩ := (hs.2 he).zero
  refine ⟨he, fun t ht => ?_⟩
  have := hpre.length_le
  obtain ⟨hh, hc⟩ := hb t ht
  exact ⟨by omega, by omega⟩

end Perennial.EtcdGrove.CorruptionCheck
end
