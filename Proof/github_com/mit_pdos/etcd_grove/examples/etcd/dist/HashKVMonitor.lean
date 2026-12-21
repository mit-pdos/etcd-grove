/- The checker compares against one local sample, after its barrier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapter
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashBarrier
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashKVRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachSwap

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

/-- The wait group's count stays fixed. Keep the return update outside
the call so neither the backend nor the checker needs a wait-group name. -/
theorem monitor_borrow0 (s : Loc) (γg : GoNames) :
    srvGoAttachOk (GF := GF) s γg ∗ goRunning γg ∗ levelTok 1 ⊢
    |={⊤}=> levelTok 0 ∗ (levelTok 0 ={⊤}=∗ goRunning γg ∗ levelTok 1) := by
  iintro ⟨#Hok, Hr, Ht⟩
  imod goAttach_lend0 s γg $$ [$Hok $Hr $Ht] with ⟨Hp, H0⟩
  imodintro
  iframe H0
  iintro H0
  iapply goAttach_return0 s γg $$ [$Hok $Hp $H0]

variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

omit [GooseSemantics] go_gctx sem raftAsm srv_sem in
private theorem floors_unpack (γr : ReadNames) (obs : List (w64 × w64)) :
    ([∗list] o ∈ obs, □ localFloor (GF := GF) γr o.1 o.2) ⊢
    ∃ peers : List (List EntryModel × w64 × w64),
      ⌜peers.map Prod.snd = obs ∧ ∀ t ∈ peers, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧
        sint.Z t.2.2 ≤ crevOf γr.kv t.1⌝ ∗
      ([∗list] P ∈ peers.map Prod.fst, appliedPrefixLb γr P) := by
  induction obs with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; simp
    · rw [List.map_nil]; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons o obs ih =>
    iintro ⟨#Ho, Hobs⟩
    iunfold localFloor at Ho
    icases Ho with ⟨%P, #HP, %hp⟩
    icases ih $$ Hobs with ⟨%ts, %ht, Hts⟩
    iexists ((P, o) :: ts)
    isplitr
    · ipureintro; exact ⟨by simp only [List.map_cons, ht.1], List.forall_mem_cons.mpr ⟨hp, ht.2⟩⟩
    · rw [List.map_cons]; iframe HP Hts

variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The first method of storageHashOk, including every observation. -/
def storageHashByRev (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (Th : IProp GF)
    (h : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜h = interface.mkOk ty v⌝ ∗
    □ ∀ (obs : List (w64 × w64)),
      {{ Th ∗ [∗list] o ∈ obs, □ localFloor γr o.1 o.2 }}
        (App (Val #(methods ty go!"HashByRev" v)) (Val #(W64 0)))
      {{ (kh : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #kh #cur) #err);
          Th ∗ ⌜err = GoInterface.nil⌝ ∗ ⌜kh.Revision' = cur ∧ 1 ≤ sint.Z cur⌝ ∗
          □ hashAnswerOk γ γk kh.Revision' kh.CompactRevision' kh.Hash' ∗
          ⌜∀ o ∈ obs, sint.Z o.1 ≤ sint.Z cur ∧ sint.Z o.2 ≤ sint.Z kh.CompactRevision'⌝ }})

instance storageHashByRev_persistent (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (Th : IProp GF) (h : GoInterface) : Persistent (storageHashByRev γ γk γr Th h) := by
  unfold storageHashByRev; infer_instance

/-- The applied invariant gives lower bounds before the call. At its read
update we get the actual log and compaction revision, which may have
advanced separately since the barrier. -/
theorem storageHashByRev_of_store (hp : persistent.law (GF := GF))
    (hr : mvccState_reachable.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (h : GoInterface) :
    srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs ∗ hashStoreAnswer E.γ h ⊢
    storageHashByRev γ γk γr iprop(levelTok 0 ∗ mvccReaders E.γ 1) h := by
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) E.kv E.γ γr false E.γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp E.kv E.γ _ _ E.γs
  iintro ⟨#Hi, ⟨#Hk, %hchain⟩, #Hs⟩
  iunfold hashStoreAnswer at Hs
  icases Hs with ⟨%ty, %v, %he, #Hcall⟩
  iunfold storageHashByRev
  iexists ty, v
  isplitr
  · ipureintro; exact he
  imodintro
  iintro %obs %R
  imodintro
  iintro ⟨⟨Ht, Hr⟩, Hobs⟩ HR
  icases floors_unpack γr obs $$ Hobs with ⟨%peers, %hok, HPs⟩
  imod peer_floors s E γr peers hok.2 $$ [$Hi $HPs] with ⟨%A, #HL, #Hfloor, %hb⟩
  ihave Hkg : srvApi.kvStoreInvG E.kv E.γ (srvApi.kvNx γr) (srvApi.crevOk γr) E.γs $$ []
  · rw [← srvApi.kvStoreInv_eq _ _ _ false]; iexact Hk
  ihave Hau := srvApi.au_read (srvApi.kvNx γr) (srvApi.crevOk γr) hp hr E.kv E.γ E.γs _
    $$ Hkg HL
  ihave Hau := hashRead_floor E.γ _ _ $$ [$Hfloor $Hau]
  iapply Hcall $$ %(W64 0) %(fun σ => iprop(srvApi.kvReadAtG (srvApi.kvNx γr)
    (srvApi.crevOk γr) E.γs (kvModel γr.kv A) σ ∗ ⌜crevOf γr.kv A ≤ σ.crev⌝)) %R [$Ht $Hr Hau]
  · iunfold srvApi.auRead at Hau; iexact Hau
  inext
  iintro %kh %cur %err ⟨Ht, Hr, -, Hpost⟩
  iunfold hashSamplePost at Hpost
  icases Hpost with ⟨%σ, ⟨Hread, %hfloor⟩, %hs⟩
  iunfold srvApi.kvReadAtG at Hread
  icases Hread with ⟨%hpre, -, #Hnx, -, #Hco, -⟩
  iunfold srvApi.kvNx at Hnx
  icases Hnx with ⟨%B, #HB, %hB⟩
  iunfold srvApi.crevOk at Hco
  ihave #Hc := kvCpAt_committed γr _ hchain $$ Hco
  have herr := hs.1 rfl
  have ha := hs.2 herr
  obtain ⟨-, hrev, hpos, hcur, hcmp⟩ := ha.zero
  rw [← hB.1] at ha
  icases hashAnswerOk_of_sample γ γk γr hm B σ.crev _ kh cur (by decide) ha $$ [$HB $Hc]
    with ⟨#Hanswer, -⟩
  iapply HR
  iframe Ht Hr Hanswer
  ipureintro
  refine ⟨herr, ⟨hrev, hpos⟩, ?_⟩
  rw [← hok.1]
  intro o ho
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
  obtain ⟨hh, hc⟩ := hb t ht
  have := hpre.length_le
  exact ⟨by omega, by omega⟩

end Perennial.EtcdGrove.CorruptionCheck
end
