/- Linked hash read. The cached and fresh paths consume the same
caller-supplied atomic update at their respective revision samples. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorage
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ReadApi
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.hashStorage__HashByRev
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.store__hashByRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem mvcc.store.hashByRev.wp_answer
    (s : Loc) (γ : mvcc.StoreNames) (rev : w64)
    (Q : mvcc.api.MvccState → IProp GF) :
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
          mvcc.isStore s γ ∗ mvcc.storeReaderC s γ ∗ mvcc.api.hashSampleAU γ Q }}
        (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"hashByRev")) (Val #rev))
      {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
          mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err ∗ mvcc.api.hashSamplePost Q rev h cur err }} := by
  iintro %Φ ⟨#Hpkg, #Hs, Hrd, Hau⟩ HΦ
  iunfold mvcc.api.hashSampleAU at Hau
  ihave Hcb := mvcc.api.readCbC_of_au γ Q $$ Hau
  iapply (mvcc.store.hashByRev.wp_proofSample mvcc.treeIndex.wp_Keep mvcc.wp_unsafeHashByRev
    time.Duration.wp_Seconds s γ rev (fun L c => iprop(∃ σ : mvcc.api.MvccState, Q σ ∗
      ⌜σ.log = L ∧ σ.crev = c ∧ mvcc.api.MvccReachable σ⌝))) $$ [$Hpkg $Hs $Hrd $Hcb]
  iintro !> %h %cur %err ⟨Hrd, Herr, %L, %c, ⟨%σ, HQ, %hs⟩, %ha⟩
  iapply HΦ
  iframe Hrd Herr
  iunfold mvcc.api.hashSamplePost
  iexists σ; iframe HQ
  ipureintro
  obtain ⟨rfl, rfl, hreach⟩ := hs
  obtain ⟨R, hR, -⟩ := mvcc.snap.reach_shape σ hreach
  rcases ha with ⟨hpos, hne⟩ | ⟨he, hok⟩
  · exact ⟨by intro h0; subst rev; word, fun h => (hne h).elim⟩
  · exact ⟨fun _ => he, fun _ => hok (by rw [hR, List.length_append]; simp)⟩

theorem mvcc.hashStorage.HashByRev.wp_linked_answer [ThreadBoundLe GF (2 ^ 30)]
    (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64) (T : IProp GF)
    (Q : mvcc.api.MvccState → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        mvcc.hashStorageOk hp γ.api ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
        levelTok 0 ∗ T ∗ mvcc.readerLoan s γ T ∗ mvcc.api.hashSampleAU γ Q }}
      (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
    {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
        levelTok 0 ∗ T ∗ mvcc.hashErrOk err ∗ mvcc.api.hashSamplePost Q rev h cur err }} :=
  mvcc.hashStorage.HashByRev.wp_answer hp s γ rev T Q (mvcc.store.hashByRev.wp_answer s γ rev Q)

theorem mvcc.api.store.HashStorage.wp_linked_answer [ThreadBoundLe GF (2 ^ 30)] :
    mvcc.api.store.HashStorage.answer (GF := GF) :=
  mvcc.api.store.HashStorage.wp_proofAnswer mvcc.hashStorage.HashByRev.wp_linked_answer

theorem mvcc.api.watchableStore.HashStorage.wp_linked_answer [ThreadBoundLe GF (2 ^ 30)] :
    mvcc.api.watchableStore.HashStorage.answer (GF := GF) :=
  mvcc.api.watchableStore.HashStorage.wp_proofAnswer mvcc.hashStorage.HashByRev.wp_linked_answer

end proof
end EtcdGrove
end Perennial
