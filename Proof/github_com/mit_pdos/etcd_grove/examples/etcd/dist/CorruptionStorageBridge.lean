/-
**The member's hash storage gives the checker its storage clauses** (#99, 2026-12-19): `storageHashOk`
(`CorruptionCheckerAdapter.lean`) of the hash storage `h` that `HashStorage()` returned for the member's
store, at `Th = levelTok 0 ∗ mvccReaders E.γ 1`, from the server's facts on that store:

* `HashByRev(0)`: codex-1's `storageHashByRev_of_store` (`HashKVMonitor.lean`), from the applied
  invariant (the local floors), the store invariant (`hashStoreInv`) and mvcc's `hashStoreAnswer`;
* `Hashes()`: here, `storageHashes_of_store`, from the store invariant and mvcc's `hashStoreHashes`
  (`Api/HashStorageHashes.lean`): every entry of the copy is a stored compaction hash (`hashOk`), which,
  read against the store's state under the store invariant (`hashOk_state`: a digest of the state's
  log, at a compaction revision at most the state's), is a hash of a committed prefix of the common
  history (`hashAnswerOk`, through the invariant's committed witnesses `kvNx` and `crevOk`).

The two clauses are on the one interface value `h`: `interface.mkOk` is injective, so their
witnesses `(ty, v)` agree (`storageHashOk_of_store`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVMonitor
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorageHashes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The second method of `storageHashOk`: `Hashes()` returns hash answers of the common history. -/
def storageHashes (γ : ServerRaftNames) (γk : KVNames) (Th : IProp GF) (h : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜h = interface.mkOk ty v⌝ ∗
    □ {{ Th }}
        (App (Val #(methods ty go!"Hashes" v)) (Val #()))
      {{ (sl : GoSlice), RET #sl; Th ∗
          ∃ hs : List KeyValueHash, sl ↦* hs ∗
            [∗list] kh ∈ hs, □ hashAnswerOk γ γk kh.Revision' kh.CompactRevision' kh.Hash' }})

instance storageHashes_persistent (γ : ServerRaftNames) (γk : KVNames) (Th : IProp GF)
    (h : GoInterface) : Persistent (storageHashes γ γk Th h) := by
  unfold storageHashes; infer_instance

/-- Every certified hash of a copy, read against one state of the store. -/
theorem hashesOk_state (kv : GoInterface) (g : MvccName) (σ : MvccState) :
    ∀ xs : List KeyValueHash,
    isMvcc (GF := GF) kv g ∗ hashesOk g xs ∗ mvccState g σ ⊢
      mvccState g σ ∗ ⌜∀ kh ∈ xs, mvcc.LogB σ.log ∧ mvcc.hashAtLog σ.log σ.crev kh⌝
  | [] => by
    iintro ⟨-, -, Hs⟩
    iframe Hs
    ipureintro; simp
  | x :: xs => by
    iintro ⟨#Hmv, #Hok, Hs⟩
    iunfold hashesOk at Hok
    ihave #Hx := Hok $$ %x %(List.mem_cons_self)
    ihave #Hxs : hashesOk g xs $$ []
    · iunfold hashesOk
      iintro !> %kh %hm
      iapply Hok $$ %kh %(List.mem_cons_of_mem x hm)
    icases hashOk_state kv g x σ $$ [$Hmv $Hx $Hs] with ⟨Hs, %h1⟩
    icases hashesOk_state kv g σ xs $$ [$Hmv $Hxs $Hs] with ⟨Hs, %h2⟩
    iframe Hs
    ipureintro
    exact List.forall_mem_cons.mpr ⟨h1, h2⟩

/-- Hashes of one state's log `kvModel A`, at compaction revisions at most a committed `B`'s, are hash
answers of the common history. -/
theorem hashAnswers_of_prefixes (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A B : List EntryModel) (c : Int) (hcB : c ≤ crevOf γr.kv B) :
    ∀ xs : List KeyValueHash,
    (∀ kh ∈ xs, mvcc.LogB (kvModel γr.kv A) ∧ mvcc.hashAtLog (kvModel γr.kv A) c kh) →
    srvRLogLb (GF := GF) γr.raft A ∗ srvRLogLb γr.raft B ⊢
      [∗list] kh ∈ xs, □ hashAnswerOk γ γk kh.Revision' kh.CompactRevision' kh.Hash'
  | [], _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | x :: xs, hx => by
    iintro ⟨#HA, #HB⟩
    obtain ⟨hb, hc, hcr, hr, hf, hd⟩ := hx x List.mem_cons_self
    ihave #H1 := hashAnswerOk_of_prefixes γ γk γr hm A B _ _ _ hb hc hcr hr
      (Int.le_trans hf hcB) hd $$ [$HA $HB]
    ihave H2 := hashAnswers_of_prefixes γ γk γr hm A B c hcB xs
      (fun kh hk => hx kh (List.mem_cons_of_mem x hk)) $$ [$HA $HB]
    iframe H1 H2

/-- **`Hashes()` of the member's hash storage** (`storageHashOk`'s second clause): the store invariant
(the store's state's log and compaction revision committed) and mvcc's certified copies. -/
theorem storageHashes_of_store (hp : persistent.law (GF := GF))
    (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (h : GoInterface) :
    hashStoreInv E.kv E.γ γr E.γs ∗ hashStoreHashes E.γ h ⊢
    storageHashes γ γk iprop(levelTok 0 ∗ mvccReaders E.γ 1) h := by
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) E.kv E.γ γr false E.γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp E.kv E.γ _ _ E.γs
  haveI := fun σ => hp.2.2.2.2.2.1 E.γ σ
  haveI := hp.1 E.kv E.γ
  iintro ⟨⟨#Hk, %hchain⟩, #Hs⟩
  iunfold hashStoreHashes at Hs
  icases Hs with ⟨%ty, %v, %he, #Hcall⟩
  iunfold storageHashes
  iexists ty, v
  isplitr
  · ipureintro; exact he
  imodintro
  iintro %Φ !> ⟨Ht, Hr⟩ HΦ
  iapply wp_fupd
  iapply Hcall $$ [$Ht]
  iintro !> %sl ⟨Ht, %xs, Hsl, #Hok⟩
  iunfold srvApi.kvStoreInv at Hk
  icases Hk with ⟨#Hmv, #Hinv⟩
  iinv Hinv with ⟨%σ, >Hst, Hgs, Hcr, Hsg, Hnl, >#Hnx, Hnx', Hrc, >#Hco⟩ Hclose
  icases hashesOk_state E.kv E.γ σ xs $$ [$Hmv $Hok $Hst] with ⟨Hst, %hx⟩
  imod Hclose $$ [Hst Hgs Hcr Hsg Hnl Hnx' Hrc] with -
  · inext; iexists σ; iframe; iframe Hnx Hco
  iunfold srvApi.kvNx at Hnx
  icases Hnx with ⟨%A, #HA, %hA⟩
  iunfold srvApi.crevOk at Hco
  ihave #Hc := kvCpAt_committed γr _ hchain $$ Hco
  iunfold compactCommitted at Hc
  icases Hc with ⟨%B, #HB, %hB⟩
  imodintro
  iapply HΦ
  iframe Ht Hr
  iexists xs
  iframe Hsl
  rw [← hA.1] at hx
  iapply hashAnswers_of_prefixes γ γk γr hm A B σ.crev hB xs hx $$ [$HA $HB]

/-- **The member's hash storage meets the checker's storage contract** (`storageHashOk`, at
`Th = levelTok 0 ∗ mvccReaders E.γ 1`): its applied invariant (`srvAppliedInvM`, for the local floors), its
store invariant (`hashStoreInv`) and the two method contracts mvcc's `HashStorage()` gives on `h`
(`hashStoreAnswer`, `hashStoreHashes`: `mvcc.api.store.HashStorage.answerH`). -/
theorem storageHashOk_of_store (hp : persistent.law (GF := GF))
    (hr : mvccState_reachable.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (h : GoInterface) :
    srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs ∗ hashStoreAnswer E.γ h ∗
      hashStoreHashes E.γ h ⊢
    storageHashOk γ γk γr iprop(levelTok 0 ∗ mvccReaders E.γ 1) h := by
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) E.kv E.γ γr false E.γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp E.kv E.γ _ _ E.γs
  iintro ⟨#Hi, #Hk, #Ha, #Hh⟩
  ihave #H1 := storageHashByRev_of_store hp hr s E γ γk γr hm h $$ [$Hi $Hk $Ha]
  ihave #H2 := storageHashes_of_store hp E γ γk γr hm h $$ [$Hk $Hh]
  iunfold storageHashByRev at H1
  icases H1 with ⟨%ty, %v, %he, #HB⟩
  iunfold storageHashes at H2
  icases H2 with ⟨%ty', %v', %he', #HH⟩
  rw [he, interface_mkOk_inj] at he'
  obtain ⟨rfl, rfl⟩ := he'
  iunfold storageHashOk
  iexists ty, v
  isplitr
  · ipureintro; exact he
  iframe HB HH

end Perennial.EtcdGrove.CorruptionCheck
end
