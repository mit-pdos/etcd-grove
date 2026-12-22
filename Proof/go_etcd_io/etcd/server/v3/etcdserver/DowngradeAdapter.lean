/-
**The adapter of the server, as the manager of downgrades' server** (`version.managerServerOk`; #102 item 10, 2026-12-22):
`srvManagerOk`, over the specs of the adapter's methods, for the proofs of `downgradeValidate`, `downgradeEnable` and
`downgradeCancel`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvDowngrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__LinearizableReadNotify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetDowngradeInfo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The adapter `sv` of the server `s`, as the manager's server**: the cluster's version `3.0` or this server's
(`apply.clusterMMOk`), the downgrade record never enabled (`version.dgRecOk`), and **no permission for `DowngradeEnable` or
`DowngradeCancel`** (`False`): the manager calls them only after an allowed target, or an enabled record, and the server's
callers show there is neither. Whoever verifies a real downgrade replaces the two `False`s by a permission to propose the
record, with specs of the two methods. -/
theorem srvManagerOk
    (hLRN : serverVersionAdapter.LinearizableReadNotify.spec (GF := GF) (hG := hG))
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sv : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvVersionAdapter s sv ∗ srvDgView s γr ∗ mvcc.txnCtx ctx cd ⊢
    version.managerServerOk (srvReadReader s γr) ctx apply.clusterMMOk (fun en => en = false)
      (fun _ => iprop(False)) iprop(False) sv := by
  iintro ⟨#Hpkg, #Hsv, #Hview, #Hctx⟩
  iunfold srvVersionAdapter at Hsv
  icases Hsv with ⟨%va, %hsv, #Hva⟩
  subst hsv
  iunfold srvDgView at Hview
  icases Hview with ⟨-, ⟨%cl, #Hcl, #Hrc, -⟩, #Hread⟩
  iunfold version.managerServerOk
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ !> HT HΦ
    wp_apply hLRN va s γr ctx cd $$ [HT] as %err ⟨HT, #Hae⟩
    · iframe #; iframe HT
    iapply HΦ
    iframe HT Hae
  isplitr
  · iintro !> %Φ !> HT HΦ
    wp_apply hGCV va s cl $$ [] as %cv Hcv
    · iframe #
    iapply HΦ
    iframe
  isplitr
  · iintro !> %Φ !> HT HΦ
    iapply wp_fupd
    wp_apply hGDI va s cl $$ [] as %d Hd
    · iframe #
    icases Hd with ⟨%tv, %en, Hd, %hen⟩
    ipersist Hd
    imodintro
    iapply HΦ
    iframe HT
    iexists tv, en
    iframe Hd
    ipureintro; exact hen
  isplitr
  · iintro !> %t %x %Φ !> ⟨-, -, H⟩ -
    iexfalso; iexact H
  · iintro !> %Φ !> ⟨-, H⟩ -
    iexfalso; iexact H

/-- A target `ma.mi.0` that some version of the cluster allows is one the version string names. -/
theorem srvDgAllowed_of {v : GoString} {ma mi : w64} {o : GoString}
    (hv : version.dgVersion v = some (ma, mi))
    (h : ∃ cv, apply.clusterMMOk cv ∧
      version.allowedFrom cv (github_com.Masterminds.semver.v3.Version.mk ma mi (W64 0) go!"" go!"" o)) :
    srvDgAllowed v := by
  obtain ⟨cv, hcv, hal⟩ := h
  obtain ⟨h1, h2⟩ := (version.allowedFrom_iff cv ma mi o).1 hal
  exact ⟨cv, hcv, by rw [hv, h1, h2]⟩

end defs

end EtcdGrove
end Perennial
