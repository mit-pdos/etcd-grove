/- Lean-first (no Rocq counterpart).

**The born data store's open backend `Close` (`dataU.backendClose.spec` on `DataBorn`)** (X04 hole #9 / Step 2 of
switching `X04.member` from `FDU` to `DataBorn` + `RestDBw`; I-B, I-F).

`bootstrappedBackend.Close` (`bootstrap.go:180-182`: `s.be.Close()`, its error dropped) on `bootstrap`'s error arms
(`:113`, `:120`, `:127`): consumes `backendB`'s `bkCloseU` pieces (the record read-only, the backend's persistent
handles at the crash-mode tag, and the open token `bOpen γB 1`), leaving `cmtInvKc` on its closed side (covered by
`bornRun_crash`) and returning `isDataStoreOB` unchanged.

Proof tier: a theorem over its callee's spec. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (atCtxD)

section close
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **`bootstrappedBackend.Close` on `DataBorn`** (the exact shape of `dataU.backendClose.spec` over `isDataStoreOB`
and `backendB`): consumes `bkCloseU` at either of `Finalize`'s stages and returns `isDataStoreOB` unchanged. -/
theorem dataBorn.backendClose_wp (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hClose : letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      bootstrappedBackend.Close.spec (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isDataStoreOB c img eqD L γd WLb ∗ backendB c img eqD p L γd bkl Lk γr k0 Ir cfg fin WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); isDataStoreOB c img eqD L γd WLb }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd bkl Lk γr k0 Ir cfg fin
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold backendB at HU
  icases HU with ⟨%γf, %g, %x, %γB, %be0, %P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0,
    #Hbd, %hgn, #Hs, Hv, #Hx, #Hci, -, HC, Hr⟩
  iunfold bkCloseB at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %Pr, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (hClose bkl bk γB P W Pk Pr be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

end close

end Skel
end etcd_dist
end EtcdGrove
end Perennial
