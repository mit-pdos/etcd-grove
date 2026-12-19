/- The hash storage's `Hashes()` at the API (#99, 2026-12-19): a copy of the stored hashes, each
with the store's evidence (`hashOk`). `HashStorage()` gives it together with `hashStoreAnswer` on the
same interface value (`KV.HashStorage.answerH`; proved in `HashStorageHashesAnswer.lean`). -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashEvidence

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The hashes a copy holds: each certified by the store `γ` (`hashOk`, a digest of the store's
notified log at an already compacted revision). -/
def hashesOk (γ : MvccName) (xs : List KeyValueHash) : IProp GF :=
  iprop(□ ∀ kh : KeyValueHash, ⌜kh ∈ xs⌝ -∗ hashOk γ kh)

instance hashesOk_persistent (γ : MvccName) (xs : List KeyValueHash) :
    Persistent (hashesOk (GF := GF) γ xs) := by unfold hashesOk; infer_instance

/-- A reusable `Hashes()` method on the hash storage `hs` (persistent): with a level-0 token (a reader
slot of the storage's lock), given back, it returns a fresh slice of hashes of the store `γ`. -/
def hashStoreHashes (γ : MvccName) (hs : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜hs = interface.mkOk ty v⌝ ∗
    □ {{ levelTok 0 }}
        (App (Val #(methods ty go!"Hashes" v)) (Val #()))
      {{ (sl : GoSlice), RET #sl; levelTok 0 ∗ ∃ xs : List KeyValueHash, sl ↦* xs ∗ hashesOk γ xs }})

instance hashStoreHashes_persistent (γ : MvccName) (hs : GoInterface) :
    Persistent (hashStoreHashes (GF := GF) γ hs) := by
  unfold hashStoreHashes; infer_instance

/-- **Every certified hash of a copy, read against one state of the store**: a digest of the state's
log at a compaction revision at most the state's (`hashOk_state`, for each). -/
theorem hashesOk_state (hp : persistent.law (GF := GF)) (kv : GoInterface) (g : MvccName)
    (σ : MvccState) : ∀ xs : List KeyValueHash,
    isMvcc (GF := GF) kv g ∗ hashesOk g xs ∗ mvccState g σ ⊢
      mvccState g σ ∗ ⌜∀ kh ∈ xs, mvcc.LogB σ.log ∧ mvcc.hashAtLog σ.log σ.crev kh⌝
  | [] => by
    iintro ⟨-, -, Hs⟩
    iframe Hs
    ipureintro; simp
  | x :: xs => by
    haveI := hp.1 kv g
    iintro ⟨#Hmv, #Hok, Hs⟩
    iunfold hashesOk at Hok
    ihave #Hx := Hok $$ %x %(List.mem_cons_self)
    ihave #Hxs : hashesOk g xs $$ []
    · iunfold hashesOk
      iintro !> %kh %hm
      iapply Hok $$ %kh %(List.mem_cons_of_mem x hm)
    icases hashOk_state kv g x σ $$ [$Hmv $Hx $Hs] with ⟨Hs, %h1⟩
    icases hashesOk_state hp kv g σ xs $$ [$Hmv $Hxs $Hs] with ⟨Hs, %h2⟩
    iframe Hs
    ipureintro
    exact List.forall_mem_cons.mpr ⟨h1, h2⟩

/-- `HashStorage()` with both of its methods' contracts on the one value it returns. -/
abbrev KV.HashStorage.answerH (ty : go.GoType) (v : val) : Prop :=
  ∀ γ : MvccName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      isMvcc (interface.mkOk ty v) γ }}
    (App (Val #(methods ty go!"HashStorage" v)) (Val #()))
  {{ (hs : GoInterface), RET #hs; hashStoreAnswer γ hs ∗ hashStoreHashes γ hs }}

abbrev store.HashStorage.answerH : Prop :=
  ∀ s : Loc, KV.HashStorage.answerH (GF := GF) (go.GoType.PointerType store.ty) #s

abbrev watchableStore.HashStorage.answerH : Prop :=
  ∀ s : Loc, KV.HashStorage.answerH (GF := GF) (go.GoType.PointerType watchableStore.ty) #s

end Perennial.EtcdGrove.mvcc.api

end
