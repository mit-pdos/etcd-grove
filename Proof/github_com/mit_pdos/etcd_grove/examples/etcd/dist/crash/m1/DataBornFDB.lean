/- Lean-first (no Rocq counterpart).

**The born store's boot operations at `FDB`** (Data/K1 lead 22; I-F, I-B; T1's assignment #92 7665628331): the
`DataUI` laws of `skel/Specs/BootOps.lean` that the fresh-start walk (W02) takes of the data store, at the born store's
realization `FDB` (`DataBornFreshUI.lean`, agy-1's step 3), each over the representation-level triple of the born store
(`DataBornTouch.lean`, `DataBornRemove.lean`, ...).

* `dataU.touchData_holdsB`: `TouchDirAll(cfg.DataDir)` (`bootstrap.go:63`) over `dataBornTouchData_wp`: the pre-open
  handle `isDataStoreUB` in, the same handle back on success (no abstract change), a printable error otherwise.
* `snapHB`/`snapUB` (Data/K1 lead 23, proposed #92 7666083999 as `FDB.snapU`; codex-1 agreed on `snapHB`'s shape,
  7666105875): the snapshotter handle `bootstrapSnapshot` gives; `snapUB_is` is `dataU.snapIs.law`'s content.
* `dataBornRemoveFDB_wp`: `removeBackendDurably(cfg)` (`bootstrap.go:93`) over `dataBornRemove_wp`, from
  `isDataStoreUB ∗ snapUB` (`dataU.removeBackendDurably.spec` at `FDB` once `FDB.snapU := snapUB c L`).

Defs tier: theorems over the Go calls that take their callees' specs as hypotheses (as `DataUTouchS.lean`'s
`dataU.touchData_holds` at `FDU`); no `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTouch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section top
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`dataU.touchData.spec` at the born store's realization `FDB`** (I-F, I-B; `bootstrap.go:63`, W02's D53): the
pre-open handle `isDataStoreUB` (the store pinned to `γd`, code's view at `rest none none`) is `CodeDB` at the pin's
floor name; `dataBornTouchData_wp` probes the data directory under the rest arm's window and gives `CodeDB` back, at a
generation whose names the store's invariant ties to the same floor name (`gnAtB`), so the handle is back
(`isDataStoreUD = isDataStoreUB` at `FDB`). On an error, nothing but the error's printability (the spec's error arm). -/
theorem dataU.touchData_holdsB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.touchData.spec (FDB c img eqD p L) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  wp_apply (dataBornTouchData_wp L hT c img eqD γd γf (walLbF (P := skelP) walOf γf) cfg hdd) $$ [Hv]
    as %err ⟨Hc, Her⟩
  · try iframe Hpkg Hz
    try iframe #
    iunfold CodeDB
    iexists g
    iframe Hs Hv
  iunfold CodeDB at Hc
  icases Hc with ⟨%g', #Hs', Hv'⟩
  ihave #Hs2 := Hs'
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨-, %hst, -⟩
  iapply HΦ
  icases Her with (⟨%he, Hfe⟩ | %he)
  · iright
    isplitr; · ipureintro; exact he
    iexact Hfe
  · ileft
    isplitr; · ipureintro; exact he
    iunfold isDataStoreUB
    iexists γf, g'
    iframe Hpin Hs' Hv'
    ipureintro; exact hst.1

/-- (I-S, I-F; Data/K1 lead 23, #92 7666083999, codex-1 7666105875) **The born store's snapshotter handle, its common
core** (first start and restart): the data roots' pin `g.γR` at `R`, code's fraction `q` of the root's call permission
(once `member/snap` exists the rest arm keeps the other part in its snapshot row, `snapCallCB`/`dataSnapCall`, at the
same key: `callKey R (snapDirOf c.dd) = callKey R c.dd`; at `os = none` the root's whole permission is the rest arm's
`rootPermW`, so code's fraction says the snapshot directory exists), and the snapshotter over `member/snap`
(`bootstrap.go:256`, `snap.New`). -/
def snapHB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (ss : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (q : Qp), Robust.dataPin g.γR R ∗ osCallPerm (L := atCtxD L) (callKey R c.dd) q ∗
    snap.isSnapshotter ss (config.snapDirOf c.dd))

/-- (I-S, I-F; Data/K1 lead 23) **The born store's snapshotter handle at a first start** (`DataUI.snapU` of `FDB`, as
proposed): `snapHB` at the store pinned to `γd` (`bornPinD`, `gnAtB`), with the boot WAL pin at no record (`noRecord w0`:
the first start's; the restart specialization takes `snapHB` without it, codex-1 7666058090). -/
def snapUB (c : DataNU) (L : GooseLocalGS GF) (γd : GName) (ss : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (w0 : WalAbs), bornPinD γd γf ∗ ⌜gnAtB g γf ∧ noRecord w0⌝ ∗
    □ walBootPin γf w0 ∗ snapHB c L g ss)

/-- (I-S) `dataU.snapIs.law`'s content at `snapUB`: the snapshotter over the member's snapshot directory, the handle
kept. -/
theorem snapUB_is (c : DataNU) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (γd : GName) (ss : Loc) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ snapUB c L γd ss -∗ □ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ snapUB c L γd ss := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold snapUB at H
  icases H with ⟨%γf, %g, %w0, #Hpin, %hg, #HB0, Hh⟩
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  isplitr
  · rw [← hdd]; imodintro; iexact Hss
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin HB0
  isplitr; · ipureintro; exact hg
  iunfold snapHB
  iexists R, q
  iframe HpR Hq Hss

/-- (I-F; Data/K1 leads 23, 25; codex-1 7666210147, the posted `isDataStoreUM := isDataStoreUB ∗ memberMadeB`)
**The member directory made** (persistent): the data directory `jd`, a root of the machine's roots pinned at the store's
`g.γR`, names `member` durably (`osSpineDur jd [member] jm`: the discarded `.only [member]` claim naming `jm` and its
crash promise). `touchMember`'s post; `bootstrapSnapshot`'s core reads the rest arm's member level as present from it
(`memberMadeB_lvl`). -/
def memberMadeB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (jd jm : Ino), Robust.dataPin g.γR R ∗ ⌜(c.dd, jd) ∈ R⌝ ∗
    osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member"] jm)

instance memberMadeB_persistent (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) :
    Persistent (memberMadeB c L g) := by
  unfold memberMadeB; infer_instance

/-- (I-F; Data/K1 lead 25) **`memberMadeB`'s client: the rest arm's member level is present** (the minimal consumer
posted with it): against the data directory's level row (`lvlRow … member om w pk`) at the same pinned roots, the member
directory exists (`om ≠ none`). At `om = none` the level holds the whole claim (`.except []`) or its link claim names
nothing (`linkPend`), and either meets the discarded `.only [member]` claim naming a directory (`osNames_overlap`).
Mask: `osShN`; no later credit. -/
theorem memberMadeB_lvl (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots) (hR : RootsOk R) (jd : Ino)
    (hrd : (c.dd, jd) ∈ R) (hd : NamesH) (om : Option (Ino × NamesH)) (w pk : Bool) {top : Bool}
    {gc : Option GoString} {E : CoPset} (hE : ↑osShN ⊆ E) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ osSharedInv (L := atCtxD L) R -∗ Robust.dataPin g.γR R -∗ memberMadeB c L g -∗
      lvlRow L jd hd go!"member" om w pk top gc ={E}=∗ ⌜om ≠ none⌝ ∗ lvlRow L jd hd go!"member" om w pk top gc := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hsi #HpR #Hm Hl
  iunfold memberMadeB at Hm
  icases Hm with ⟨%R', %jd', %jm, #HpR', %hrd', #Hsp⟩
  ihave %eR := dataPin_agreeB g.γR R R' $$ HpR HpR'
  subst eR
  obtain rfl := roots_root_unique R hR c.dd jd jd' hrd hrd'
  rw [osSpineDur_cons]
  icases Hsp with ⟨%h, %J, #Hn, %hJ, -, -⟩
  rcases om with _ | x
  rotate_left
  · imodintro; iframe Hl; ipureintro; simp
  have hm : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
  cases pk
  · isimp only [lvlRow_none] at Hl
    icases Hl with ⟨%hp, Hc, Ht, -⟩
    imod osNames_overlap R jd _ _ _ _ _ _ go!"member" (by simp [NameSet.Mem]) hm hE
      $$ Hsi Hc Hn with ⟨%he, -, -⟩
    exact absurd he.1 (by simp)
  · isimp only [lvlRow_pend] at Hl
    icases Hl with ⟨%hp, Hc, Ht, %h1, ⟨%hlp, -⟩, Hk⟩
    imod osNames_overlap R jd _ _ _ _ _ _ go!"member" hm hm hE $$ Hsi Hk Hn with ⟨%he, -, -⟩
    have := hlp.1
    rw [he.2, hJ] at this
    cases this

theorem dataMB_sub : dataMB ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro x hx
  obtain ⟨hx1, -⟩ := Iris.Std.LawfulSet.mem_diff.1 hx
  obtain ⟨-, hx3⟩ := Iris.Std.LawfulSet.mem_diff.1 hx1
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, hx3⟩

/-- **`removeBackendDurably(cfg)` at the born store's first-start handles** (I-F, I-B; `bootstrap.go:93`, W02's D53/D54):
from the pre-open handle `isDataStoreUB` and the snapshotter handle `snapUB` (the same store by `bornPinD_agree`,
`gnAtB_agree`), `dataBornRemove_wp` at the boot WAL pin (`noRecord w0`) and code's call permission, under the
deployment's no-error premise on the backend path (`hne`); both handles back, and the client's update `d ↦ d.removed`
committed. With `FDB.snapU := snapUB c L` this is `dataU.removeBackendDurably.spec (FDB …)` at `FDB.M = dataMB`. -/
theorem dataBornRemoveFDB_wp (L : GooseLocalGS GF)
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; EtcdGrove.removeBackendDurably.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hne : FsNoErrOn (backendPathsOf c.dd)) (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isDataStoreUB c img eqD L γd ∗ snapUB c L γd ss ∗
        osAUncX (L := atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMB }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ isDataStoreUB c img eqD L γd ∗ snapUB c L γd ss ∗
        ∃ d, Q d () }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hst, Hsn, Hau⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', %hw0⟩, #HB0, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  wp_apply (dataBornRemove_wp L hspec c img eqD g γd γf (walLbF (P := skelP) walOf γf) w0 hw0 cfg hdd hne dataMB
      dataMB_sub Q) $$ [Hv Hq Hau] as %err ⟨%he, Hv, ⟨%R', %q', #HpR', Hq'⟩, HQ⟩
  · try iframe Hpkg Hz
    try iframe #
    iframe Hv Hau
    first
      | (iexists q; iframe Hq)
      | (iexists R, q; iframe HpR Hq)
      | iframe Hq
  iapply HΦ
  isplitr; · ipureintro; exact he
  isplitl [Hv]
  · iunfold isDataStoreUB
    iexists γf, g
    iframe Hpin Hs Hv
    ipureintro; exact hg
  iframe HQ
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin HB0
  isplitr; · ipureintro; exact ⟨hg, hw0⟩
  iunfold snapHB
  iexists R', q'
  iframe HpR' Hq' Hss

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
