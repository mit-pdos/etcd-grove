/- Lean-first (no Rocq counterpart).

**Milestone 1, `dataU.serverRows.law` at the realization `FDU` (the data store's; etcd-grove-d4 hSC, 2026-12-11).**
After `Finalize` (`bootstrap.go:584-599` at the fork `ffcd2bf6e`), the first start hands the open backend to `NewServer`
(`server.go:296-441`): the rows `Finalize` left (`finU`: the open's rows at stage `true`, with code's share of the backend
path's claim, code's half of the snapshot removal counter's authority and code's share of the directories
`dataHalfKA`), the open token from `backendU`'s `Close` pieces (the same token: `Finalize`'s stage `γfin` records its
names in both, decision E1), and the snapshot directory's open handle (code's copy, `dataCodePostU`) give `bootOkK`'s
backend rows at the crash tag `some i0`; `backendU` becomes its handover part `backendHoU` (the two quarters of `γfin`
rejoined), and `isDataStoreO` stays.

The realization's constants: `R.cfgOk cfg` gives the data directory (`cfg.DataDir' = c.dd`), `R.dataNamesOk` the
store's run-level names (`p.cl`, `p.N`, `img`, `c.γsd`): the premises `hcfg`, `hnames`, for the facade that sets
`R.FD L := FDU c img p lim L`.

Proof tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `newPostKM` with the leftover `bootLeftW N` and the open token is `newPostKM` at `bootLeft N`. -/
theorem newPostKM_bootLeftW_join (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino) :
    newPostKM γ P W Pk (bootLeftW N) b D t ∗ bOpen γ 1 ⊢ newPostKM γ P W Pk (bootLeft N) b D t := by
  unfold newPostKM
  iintro ⟨⟨H1, H2, HK, Hr⟩, Ho⟩
  iframe H1 H2 Hr
  iunfold bootLeft
  iunfold bootLeftW at HK
  iframe HK Ho

/-- **`bootBackendRows` at another path row**: every row but the path's is kept. -/
theorem bootBackendRows_hp (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF) (Hp Hp' : IProp GF) :
    bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) ∗ (Hp -∗ Hp') ⊢
      bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp') := by
  unfold bootBackendRows
  iintro ⟨⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17⟩, Hw⟩
  ihave H16 := Hw $$ H16
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17

end lemmas

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

-- (D67 lead 18, G1) `dataU.serverRows_holds` (the law at M1's `FDU`, used by nothing) deleted: the law's post is now
-- at the server's installed `srvPr`, which `FDU`'s open (at the default resource) does not give.

end rows

end Skel
end etcd_dist
end EtcdGrove
end Perennial
