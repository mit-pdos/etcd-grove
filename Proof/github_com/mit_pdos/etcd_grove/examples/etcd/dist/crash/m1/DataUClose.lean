/- Lean-first (no Rocq counterpart).

**Milestone 1, the open backend's `Close` (the data store's `dataU.backendClose.spec`; etcd-grove-d4 hSC, 2026-12-11).**
`bootstrappedBackend.Close` (`bootstrap.go:180-182` at the fork `ffcd2bf6e`: `s.be.Close()`, its error dropped), on
`bootstrap`'s error arms (`:113`, `:120`, `:127`), at the realization `FDU` (`DataU.lean`): `backendU`'s `Close`
pieces (`bkCloseU`: the record read-only, the backend's persistent handles at the crash-mode tag, the whole open token)
are what `bootstrappedBackend.Close.spec` takes; the opened store's handle `isDataStoreO` is kept as it is. The store's
abstract state does not move (S2): the body stays `moved`, and the backend's commit invariant (`cmtInvKc`, in the
handles' registry) is left on its closed side by `backend.backend.Close` (mode-generic,
`bootstrappedBackend.Close.spec`'s docstring), which the store's crash reads (row D6).

Proof tier: a theorem over its callee's spec. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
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

section close
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`dataU.backendClose.spec` at the realization `FDU`**, over `bootstrappedBackend.Close.spec`: `backendU`'s `Close`
pieces go to the call (at either of `Finalize`'s stages), `isDataStoreO` comes back unchanged. -/
theorem dataU.backendClose_holds (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64)
    (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    bootstrappedBackend.Close.spec (GF := GF) → dataU.backendClose.spec (FDU c imgF p lim L) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro hClose γd bkl Lk _ _ Ir cfg fin
  simp only [FDU]
  iintro %Φ ⟨#Hpkg, HO, HU⟩ HΦ
  iunfold backendU at HU
  icases HU with ⟨%g, %J, %i0, %γB, %be0, %hg, #Hs, Hv, #Hk, HC, Hst, Hr⟩
  iunfold bkCloseU at HC
  icases HC with ⟨%bk, %P, %W, %Pk, %be, %t, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  wp_apply (hClose bkl bk γB P W Pk (fun _ => iprop(True)) be t) $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  iexact HO

end close

end Skel
end etcd_dist
end EtcdGrove
end Perennial
