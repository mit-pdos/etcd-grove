/- Close the restored backend and recover its exact current bucket map. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.StopLaws

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- Once every bucket is tracked, the stop commit must leave the exact data
in the caller's claim. The claim on the path rejoins the closed inode. -/
theorem wp_trimCloseWith (γ : BNames) (b : Loc) (D : Data)
    (P : BParams) (hall : ∀ n, P.RB n = true)
    (X Y : IProp GF) (join : X ∗ bClosed γ.db D ⊢ Y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
       isBackendS γ P iprop(True) iprop(True) iprop(True) iprop(True) b ∗
       isStopChans γ P iprop(True) iprop(True) b ∗ bOpen γ 1 ∗ rbOwn γ D ∗ X }}
      (App (Val (b @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
        @!! go!"Close")) (Val #()))
    {{ RET #GoInterface.nil; Y }} := by
  iintro %Φ ⟨#Hpkg, #Hb, #Hsc, Ho, Hr, Hp⟩ HΦ
  wp_apply (backend.backend.wp_Close γ P iprop(True) iprop(True) iprop(True) iprop(True)
    (fun _ => iprop(True)) (fun _ => iprop(True)) b iprop(True) iprop(True) none)
    $$ [Ho] as %err ⟨-, %C, Hsv, Hclose⟩
  · iframe Ho; iframe #
    isplitr
    · itrivial
    iapply commitReq_true
  icases Hclose with (⟨%he, Hclosed⟩ | %hbad)
  rotate_left
  · exact absurd (show dbCloseOk from trivial) hbad
  subst err
  iunfold rbOwn at Hr
  icases bStopView_rbPart_agree γ P _ _ C (fun _ => True) D $$ [$Hsv $Hr] with ⟨-, -, %hag⟩
  have heq : D = C := by
    apply GMap.ext
    intro n
    rw [hag n trivial, rbData_lookup, ite_eq_left (hall n)]
  subst C
  iunfold bClosedM at Hclosed
  iapply HΦ
  iapply join $$ [$Hp $Hclosed]

theorem wp_trimClose (γ : BNames) (b : Loc) (path : GoString) (D : Data)
    (P : BParams) (hall : ∀ n, P.RB n = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
       isBackendS γ P iprop(True) iprop(True) iprop(True) iprop(True) b ∗
       isStopChans γ P iprop(True) iprop(True) b ∗ bOpen γ 1 ∗ rbOwn γ D ∗ bPath γ.db path }}
      (App (Val (b @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
        @!! go!"Close")) (Val #()))
    {{ RET #GoInterface.nil; fileHolds path D }} := by
  exact wp_trimCloseWith γ b D P hall _ _ (bPath_join γ.db path D)

end Perennial.EtcdGrove.restore
