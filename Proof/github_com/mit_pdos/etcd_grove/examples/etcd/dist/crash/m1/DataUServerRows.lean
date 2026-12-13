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

/-- **`dataU.serverRows.law` at the realization `FDU`** (`R.FD L = FDU c img p lim L`), with the realization's
constants: `R.cfgOk` names the store's data directory, `R.dataNamesOk` its run-level names. -/
theorem dataU.serverRows_holds (R : ImgR GF) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) (hFD : R.FD L = FDU c img p lim L)
    (hcfg : ∀ cfg, R.cfgOk cfg → cfg.DataDir' = c.dd)
    (hnames : ∀ cl N img' γsd, R.dataNamesOk L cl N img' γsd → cl = p.cl ∧ N = p.N ∧ img' = img L ∧ γsd = c.γsd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.serverRows.law R L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro cfg cl N Lk _ _ Ir img' γsd γd bkl be ss hok hn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hnames _ _ _ _ hn
  have hdd := hcfg cfg hok
  rw [hFD]
  simp only [FDU]
  iintro HO HU HF -
  -- `backendU … true`: the `Close` pieces and `γfin`'s quarter
  iunfold backendU at HU
  icases HU with ⟨%g, %J, %i0, %γB, %be0, %hg, #Hst, Hv, #Hk, HC, Hfin, -⟩
  -- `finU`: the rows at stage `true`
  iunfold finU at HF
  icases HF with ⟨%g2, %i1, %γB2, %hg2, Hr⟩
  have hgg := gnAt_agree hg hg2
  subst hgg
  iunfold backendRowsU at Hr
  icases Hr with ⟨%bk, %γA, %cil, %d, %D, %Qo0, %Qs0, #Hbk, %hp, Hrows, Hck, Hrm, Hhalf, Hfin2, Hnw⟩
  obtain ⟨hγB, hbe, hsnap, hdat⟩ := hp
  subst hγB
  isimp only [ite_true, ↓reduceIte] at Hnw
  icases Hnw with ⟨Hnew, Htoks⟩
  -- the two quarters of `γfin` name one open token
  icombine Hfin Hfin2 gives %hfa
  have hnm : bOpenNames γB = bOpenNames d.γB := by
    obtain ⟨-, h⟩ := hfa
    simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
    exact h
  icombine Hfin Hfin2 as Hfin
  iunfold bkCloseU at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  ihave Hopen := (bOpen_of_names γB d.γB 1 hnm).1 $$ Hopen
  -- the constructor's post at `bootLeft N`, at the crash tag `some i1`
  ihave Hnk := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ $$ [Hnew Htoks]
  · iframe Hnew Htoks
  ihave Hnk := newPostKM_bootLeftW_join _ _ _ _ _ _ _ _ $$ [Hnk Hopen]
  · iframe Hnk Hopen
  have htag : ((mfU (GF := GF) g).at i1).tagOf = some i1 := rfl
  rw [htag]
  -- the snapshot directory's open handle: code's copy
  iunfold isDataStoreO at HO
  icases HO with ⟨%g3, %hg3, #Hst3, Hcode⟩
  have hgg3 := gnAt_agree hg hg3
  subst hgg3
  iunfold dataCodePostU at Hcode
  icases Hcode with ⟨%i0', %b, %o, #Hk', Hfc, #Hsi⟩
  imodintro
  iexists bk, γA, cil, d, D, i1
  isplitr
  · ipureintro; exact ⟨hbe.symm, hdat⟩
  iframe Hbk Hnk Hhalf Hck
  isplitl [Hrows]
  · iapply bootBackendRows_hp $$ [Hrows]
    iframe Hrows
    iintro ⟨-, Hp⟩
    iexact Hp
  -- (P0) the floor `γd` pins is M1's removal counter; code's half of its authority is dropped (no second counter)
  iclear Hrm
  isplitl []
  · iexists g.γrm
    isplitr
    · ipureintro; exact ⟨g, hg, rfl⟩
    rw [hdd]
    iexact Hsi
  isplitl [Hfc]
  · iunfold isDataStoreO
    iexists g
    iframe Hst3
    isplitr
    · ipureintro; exact hg
    iunfold dataCodePostU
    iexists i0', b, o
    iframe Hk' Hfc Hsi
  iunfold backendHoU
  iexists g, J, i0, γB
  iframe Hst Hv Hk
  isplitr
  · ipureintro; exact hg
  isplitl [Hfin]
  · iexact Hfin
  iunfold bkHandleHoU
  iexists bk', P', W', Pk', (fun _ => iprop(True)), be', t'
  iframe Hbk' HB' HSC'
  ipureintro; exact Hbe'

end rows

end Skel
end etcd_dist
end EtcdGrove
end Perennial
