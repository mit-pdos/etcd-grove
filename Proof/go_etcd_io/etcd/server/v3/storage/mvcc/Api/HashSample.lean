/- A hash answer is indexed by the state seen at the revision read.
PeriodicCheck can publish a lower bound on the compact revision while
applying a Raft prefix and check that bound at a subsequent read. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashAnswer
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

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

@[no_expose] def compactFloor (γ : MvccName) (c : Int) : IProp GF :=
  api.crevAtLeast (γ : StoreNames).api c

instance compactFloor_persistent (γ : MvccName) (c : Int) :
    Persistent (compactFloor (GF := GF) γ c) := by unfold compactFloor; infer_instance

instance compactFloor_timeless (γ : MvccName) (c : Int) :
    Timeless (compactFloor (GF := GF) γ c) := by unfold compactFloor; infer_instance

theorem compactFloor_mono (γ : MvccName) {c c' : Int} (h : c ≤ c') :
    compactFloor (GF := GF) γ c' ⊢ compactFloor γ c := by
  unfold compactFloor api.crevAtLeast
  iintro H
  iapply monoNatLbOwn_le (api.crevN c) (by unfold api.crevN; omega) $$ H

theorem compactFloor_publish (γ : MvccName) (σ : MvccState) :
    mvccState (GF := GF) γ σ ⊢ mvccState γ σ ∗ compactFloor γ σ.crev := by
  unfold mvccState api.mvccStateI compactFloor api.crevAtLeast api.crevAuth
  iintro ⟨Ha, Hp, Hc, Hnl, %hr, #Hrc⟩
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hc
  iframe Ha Hp Hc Hnl Hrc Hlb
  ipureintro; exact hr

theorem compactFloor_sample (γ : MvccName) (σ : MvccState) (c : Int) :
    compactFloor (GF := GF) γ c ∗ mvccState γ σ ⊢ mvccState γ σ ∗ ⌜c ≤ σ.crev⌝ := by
  unfold mvccState api.mvccStateI compactFloor
  iintro ⟨#Hlb, Ha, Hp, Hc, Hnl, %hr, #Hrc⟩
  ihave %h := api.crevAtLeast_valid _ _ σ.crev c (api.reach_crev σ hr) $$ [$Hc $Hlb]
  iframe Ha Hp Hc Hnl Hrc
  ipureintro; exact ⟨hr, h⟩

def hashSamplePost (Q : MvccState → IProp GF) (rev : w64)
    (h : KeyValueHash) (cur : w64) (err : GoInterface) : IProp GF :=
  iprop(∃ σ : MvccState, Q σ ∗
    ⌜(rev = W64 0 → err = GoInterface.nil) ∧
      (err = GoInterface.nil → hashAnswerAt σ.log σ.crev rev h cur)⌝)

/-- A reusable HashByRev method on the returned interface. Each call
takes its own read update and gives back the state-dependent result. -/
def hashStoreAnswer (γ : MvccName) (hs : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜hs = interface.mkOk ty v⌝ ∗
    □ ∀ (rev : w64) (Q : MvccState → IProp GF),
      {{ levelTok 0 ∗ mvccReaders γ 1 ∗
          AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
            <{ mvccState γ σ, COMM Q σ }> }}
        (App (Val #(methods ty go!"HashByRev" v)) (Val #rev))
      {{ (kh : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #kh #cur) #err);
          levelTok 0 ∗ mvccReaders γ 1 ∗ mvcc.hashErrOk err ∗ hashSamplePost Q rev kh cur err }})

instance hashStoreAnswer_persistent (γ : MvccName) (hs : GoInterface) :
    Persistent (hashStoreAnswer (GF := GF) γ hs) := by
  unfold hashStoreAnswer
  infer_instance

/-- A stronger read accessor for callers that compare hashes. -/
abbrev KV.HashStorage.answer (ty : go.GoType) (v : val) : Prop :=
  ∀ γ : MvccName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      isMvcc (interface.mkOk ty v) γ }}
    (App (Val #(methods ty go!"HashStorage" v)) (Val #()))
  {{ (hs : GoInterface), RET #hs; hashStoreAnswer γ hs }}

abbrev store.HashStorage.answer : Prop :=
  ∀ s : Loc, KV.HashStorage.answer (GF := GF) (go.GoType.PointerType store.ty) #s

abbrev watchableStore.HashStorage.answer : Prop :=
  ∀ s : Loc, KV.HashStorage.answer (GF := GF) (go.GoType.PointerType watchableStore.ty) #s

end Perennial.EtcdGrove.mvcc.api

end
