/- Lean-first (no Rocq counterpart).

**The data directory at rest is one that etcd's `main` accepts** (p2-su-rest, 2026-12-24; I-F). `identifyDataDirOrDie`
(`server/etcdmain/etcd.go:194`) reads the data directory at every start and exits the process (`log.Fatal`) if it holds
both `member` and `proxy`; `startEtcdOrProxyV2` panics on `proxy` alone. The directory a deployment's member is started
with is `RestDBw` (or its variants with a non-return alternative and a floor), the first boot's is `RD0U`.

* `restDBwP_dataDir`: `RestDBwP` with no window lends the directory as `etcdmain.DataDir.own`, without `proxy`, and
  takes it back. The state lent is one of two (`restDataDir`): the whole claim (`own_whole`'s) while there is no
  `member`, which is so at a first start and after a crash that came before `member` was made, or `member` claimed for
  good (`own_restart`'s). There is no
  `member` only if there is no backend and no snapshot.
* `restDBw_dataDir`, `restDBwFN_dataDir`: the same at the crash invariant's forms; `rD0U_dataDir`: at the first boot's
  empty directory.
* `identify_rest`: `identifyDataDirOrDie` run on any of them returns `member` or `empty`, and the directory at rest is
  unchanged.

Defs tier: the last takes `identifyDataDirOrDie`'s spec. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestW
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestFirst
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.DataDirLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.identifyDataDirOrDie

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

/-- **The states of the data directory `jd` at rest** that `main` finds: no `member`, all names under one claim; or
`member`, a directory, claimed for good and the other names apart. -/
def restDataDir [GooseExts] (jd : Ino) (D : etcdmain.DataDir) : Prop :=
  (∃ h : NamesH, D = .there jd (.own 1) ⟨.except [], .own (1 : Qp).half, h⟩ ⟨.except [], .own (1 : Qp).half, h⟩ ∧
      D.type = go!"empty") ∨
    ∃ (jm : Ino) (hm ho : NamesH), D = .there jd (.own 1) ⟨.only [go!"member"], .discard, hm⟩
        ⟨.except [go!"member"], .own 1, ho⟩ ∧
      hm.cur !! go!"member" = some (.dir jm) ∧ D.type = go!"member"

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A root names its directory, at any fraction. -/
private theorem osPathS_self (L : GooseLocalGS GF) (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino)
    (hR : RootsOk R) (hr : (dir, j) ∈ R) : ⊢ osPathS (L := L) R dir dq j := by
  unfold osPathS
  iintro
  iexists dir, j, []
  isplitr
  · ipureintro
    exact ⟨hR, hr, (by intro c hc; simp at hc), (by simp [joinPath])⟩
  · simp only [osSpine]; itrivial

/-- A name other than the probe's and the child's is not in a level settled but for the probe. -/
private theorem lvl_absent {j : Ino} {h : NamesH} {child b : GoString} (hs : lvlOwnP j h child true)
    (h1 : b ≠ go!".touch") (h2 : b ≠ child) : h.cur !! b = none := by
  cases hc : h.cur !! b with
  | none => rfl
  | some x =>
    have := hs.2 (fun _ => True) b (by rw [(hs.1 _).1 b h1, hc]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e
    · exact absurd e h1
    · exact absurd e h2

/-- **The data directory at rest, lent as `main` takes it** (see the file header). -/
theorem restDBwP_dataDir (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    RestDBwP c img eqD o W Rm L d ⊢ ∃ (R : Roots) (qc : Qp) (jd : Ino) (D : etcdmain.DataDir),
      ⌜(c.dd, jd) ∈ R ∧ restDataDir jd D ∧ D.hasProxy = false ∧ (D.hasMember = false → d.db = none ∧ d.snaps = ∅)⌝ ∗
      osInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗ D.own R c.dd qc ∗
      (D.own R c.dd qc -∗ RestDBwP c img eqD o W Rm L d) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBwP at H
  icases H with ⟨%hp, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hd, Hm, Hs, Hr⟩, #Hpi⟩
  iunfold dataRootW at Hr
  icases Hr with ⟨#Hos, #Hab, #Hsi, %jd', Hpath, Hperm⟩
  ihave %hRok : ⌜RootsOk R⌝ $$ [Hpath]
  · iunfold osPathS at Hpath
    icases Hpath with ⟨%r, %j0, %cs, %hh, -⟩
    ipureintro; exact hh.1
  iunfold lvlRow at Hd
  icases Hd with ⟨%hl, Hn, Ht, Hlk⟩
  have hprox : hd.cur !! go!"proxy" = none := lvl_absent hl.1 (by decide) (by decide)
  rcases om with _ | m
  · -- no `member`
    have hos : os = none := hf.2.1 rfl
    subst hos
    have hmem : hd.cur !! go!"member" = none := hl.2 rfl
    simp only [lvlOff, Option.toList_none, List.map_nil, lvlDq, lvlH, orow_none, rootPermW]
    iexists R, 1, jd, .there jd (.own 1) ⟨.except [], .own (1 : Qp).half, hd⟩ ⟨.except [], .own (1 : Qp).half, hd⟩
    isplitr
    · ipureintro
      refine ⟨hf.1, .inl ⟨hd, rfl, ?_⟩, ?_, fun _ => ⟨?_, ?_⟩⟩
      · simp [etcdmain.DataDir.type, etcdmain.DataDir.hasMember, etcdmain.DataDir.hasProxy, hmem, hprox]
      · simp [etcdmain.DataDir.hasProxy, hprox]
      · exact Classical.byContradiction fun h => hf.2.2.1 (.inl h) rfl
      · exact Classical.byContradiction fun h => hf.2.2.1 (.inr h) rfl
    iframe Hos Hsi
    isplitl [Hn Hperm]
    · iapply (etcdmain.DataDir.own_whole R c.dd 1 (1 : Qp).half (1 : Qp).half jd (.own 1) (.except []) hd
        (by change _ ∉ _; simp) (by change _ ∉ _; simp)).1
      rw [Qp.half_add_half]
      iframe Hn Hperm
      iapply osPathS_self _ R c.dd (.own 1) jd hRok hf.1
    iintro HD
    icases (etcdmain.DataDir.own_whole R c.dd 1 (1 : Qp).half (1 : Qp).half jd (.own 1) (.except []) hd
      (by change _ ∉ _; simp) (by change _ ∉ _; simp)).2 $$ HD with ⟨-, Hperm, Hn⟩
    rw [Qp.half_add_half]
    iunfold RestDBwP
    iframe Hpi
    isplitr
    · ipureintro; exact hp
    iexists R, jd, hd, none, none, M, E
    isplitr
    · ipureintro; exact hf
    isplitl [Hn Ht Hlk]
    · iunfold lvlRow
      isplitr
      · ipureintro; exact hl
      simp only [lvlOff, Option.toList_none, List.map_nil, lvlDq, lvlH]
      iframe Hn Ht Hlk
    simp only [orow_none]
    iframe Hm Hs
    iunfold dataRootW
    iframe Hos Hab Hsi
    iexists jd'
    simp only [lvlDq, orow_none, rootPermW]
    iframe Hpath Hperm
  · -- `member` is there
    simp only [lvlOff, Option.toList_some, List.map_cons, List.map_nil, lvlDq, lvlH, lvlLink, orow_some]
    icases Hlk with ⟨#Hsp, Hlk⟩
    ihave Hsp' := Hsp
    rw [osSpineDur_cons]
    icases Hsp' with ⟨%hm, %J, #Hmc, %hJ, -⟩
    ihave Hq : iprop(∃ qc : Qp, osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) qc ∗
        (osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) qc -∗
          orow os (fun s => iprop(∃ (u : Option NamesH) (n : Nat), ⌜W s u ∧ settledLb s.1 s.2 n⌝ ∗
            commitLbOr L n ∗ osSpineDur jd [go!"member", go!"snap"] s.1 ∗
            Robust.dataSnapCall L (c.toN R) ∗
            rmWinRow L s.1 s.2 u ∗ dbRowP c o L s.2 d ∗
            snapCrash.rawRow none R (config.snapDirOf c.dd) c.γsd (img L) Rm M E))
          iprop(⌜M = ∅ ∧ E = ∅ ∧ ∀ s, W s none⌝ ∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ∗
            orow (linkNew none) (fun x => iprop(⌜x.2.cur !! go!"db" = none⌝ ∗
                osNames (L := Robust.atCtxD L) x.1 (.except []) (DFrac.own (1 : Qp).half) x.2))
              iprop(emp)) ∗
          orow os (fun s => osSpineDur jd' [go!"member", go!"snap"] s.1) (rootPermW L R c.dd (winQ none none)))) $$ [Hs Hperm]
    · rcases os with _ | s
      · simp only [orow_none, rootPermW]
        iexists 1
        iframe Hperm
        iintro Hperm
        iframe Hs Hperm
      · simp only [orow_some]
        icases Hs with ⟨%u, %n, %hu, Hc, Hsn, Hcall, Hrest⟩
        iunfold Robust.dataSnapCall at Hcall
        icases Hcall with ⟨%hcl, -, %qc, Hq⟩
        have hk : callKey (c.toN R).R (config.snapDirOf (c.toN R).dd) = callKey R c.dd := by
          rw [hcl.2.2]; exact callKey_joinPath hRok hf.1 _
        rw [hk]
        iexists qc
        iframe Hq
        iintro Hq
        iframe Hperm
        iexists u, n
        iframe Hc Hsn Hrest
        isplitr
        · ipureintro; exact hu
        iunfold Robust.dataSnapCall
        isplitr
        · ipureintro; exact hcl
        iframe Hos
        iexists qc
        rw [hk]; iexact Hq
    icases Hq with ⟨%qc, Hq, Hback⟩
    iexists R, qc, jd, .there jd (.own 1) ⟨.only [go!"member"], .discard, hm⟩ ⟨.except [go!"member"], .own 1, hd⟩
    isplitr
    · ipureintro
      refine ⟨hf.1, .inr ⟨J, hm, hd, rfl, hJ, ?_⟩, ?_, fun h => ?_⟩
      · simp [etcdmain.DataDir.type, etcdmain.DataDir.hasMember, hJ]
      · simp [etcdmain.DataDir.hasProxy, hprox]
      · simp [etcdmain.DataDir.hasMember, hJ] at h
    iframe Hos Hsi
    isplitl [Hn Hq]
    · iapply (etcdmain.DataDir.own_restart R c.dd qc jd (.own 1) .discard (.own 1) hm hd).1
      iframe Hn Hq Hmc
      iapply osPathS_self _ R c.dd (.own 1) jd hRok hf.1
    iintro HD
    icases (etcdmain.DataDir.own_restart R c.dd qc jd (.own 1) .discard (.own 1) hm hd).2 $$ HD with ⟨-, Hq, -, Hn⟩
    icases Hback $$ Hq with ⟨Hs, Hperm⟩
    iunfold RestDBwP
    iframe Hpi
    isplitr
    · ipureintro; exact hp
    iexists R, jd, hd, some m, os, M, E
    isplitr
    · ipureintro; exact hf
    isplitl [Hn Ht Hlk]
    · iunfold lvlRow
      isplitr
      · ipureintro; exact hl
      simp only [lvlOff, Option.toList_some, List.map_cons, List.map_nil, lvlDq, lvlH, lvlLink, orow_some]
      rw [osSpineDur_cons]
      iframe Hn Ht Hlk Hsp
    simp only [orow_some]
    iframe Hm Hs
    iunfold dataRootW
    iframe Hos Hab Hsi
    iexists jd'
    simp only [lvlDq]
    iframe Hpath Hperm

/-- `restDBwP_dataDir` at the crash invariant's `RestDBw`. -/
theorem restDBw_dataDir (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    RestDBw c img eqD w L d ⊢ ∃ (R : Roots) (qc : Qp) (jd : Ino) (D : etcdmain.DataDir),
      ⌜(c.dd, jd) ∈ R ∧ restDataDir jd D ∧ D.hasProxy = false ∧ (D.hasMember = false → d.db = none ∧ d.snaps = ∅)⌝ ∗
      osInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗ D.own R c.dd qc ∗
      (D.own R c.dd qc -∗ RestDBw c img eqD w L d) :=
  restDBwP_dataDir c img eqD (noRecord w) noWin (rmLawW w d) L d

/-- `restDBwP_dataDir` at `RestDBwFN`, a member's rest form at a restart: the non-return alternative and the floor
stay with the lender. -/
theorem restDBwFN_dataDir (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : Perennial.EtcdGrove.Robust.WalAbs → IProp GF)
    (w : Perennial.EtcdGrove.Robust.WalAbs) (L : GooseLocalGS GF) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    RestDBwFN c img eqD NR w L d ⊢ ∃ (R : Roots) (qc : Qp) (jd : Ino) (D : etcdmain.DataDir),
      ⌜(c.dd, jd) ∈ R ∧ restDataDir jd D ∧ D.hasProxy = false ∧ (D.hasMember = false → d.db = none ∧ d.snaps = ∅)⌝ ∗
      osInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗ D.own R c.dd qc ∗
      (D.own R c.dd qc -∗ RestDBwFN c img eqD NR w L d) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBwFN at H
  icases H with ⟨H, Hfl⟩
  iunfold RestDBwN at H
  icases restDBwP_dataDir c img eqD (noRecord w) noWin (rmLawWN NR w d) L d $$ H with ⟨%R, %qc, %jd, %D, %hD, #Hos, #Hsi, HD, Hb⟩
  iexists R, qc, jd, D
  iframe Hos Hsi HD
  isplitr
  · ipureintro; exact hD
  iintro HD
  iunfold RestDBwFN
  iframe Hfl
  iunfold RestDBwN
  iapply Hb $$ HD

/-- **The first boot's empty data directory** (`RD0U`), lent as `main` takes it: no `member`. -/
theorem rD0U_dataDir (c : DataNU) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    RD0U c L ⊢ ∃ (R : Roots) (qc : Qp) (jd : Ino) (D : etcdmain.DataDir),
      ⌜(c.dd, jd) ∈ R ∧ restDataDir jd D ∧ D.hasProxy = false ∧ D.hasMember = false⌝ ∗
      osInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗ D.own R c.dd qc ∗
      (D.own R c.dd qc -∗ RD0U c L) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RD0U at H
  icases H with ⟨%R, %jd, %h, %hp, Htl, Hn, #Hos, #Hab, #Hsi, Hp, Hcp⟩
  obtain ⟨hR, hset, hin, hm⟩ := hp
  have hprox : h.cur !! go!"proxy" = none := by
    cases hc : h.cur !! go!"proxy" with
    | none => rfl
    | some x => exact absurd (hin _ (by rw [hc]; rfl)) (by decide)
  iexists R, 1, jd, .there jd (.own 1) ⟨.except [], .own (1 : Qp).half, h⟩ ⟨.except [], .own (1 : Qp).half, h⟩
  isplitr
  · ipureintro
    refine ⟨hR, .inl ⟨h, rfl, ?_⟩, ?_, ?_⟩
    · simp [etcdmain.DataDir.type, etcdmain.DataDir.hasMember, etcdmain.DataDir.hasProxy, hm, hprox]
    · simp [etcdmain.DataDir.hasProxy, hprox]
    · simp [etcdmain.DataDir.hasMember, hm]
  iframe Hos Hsi
  isplitl [Hn Hp Hcp]
  · iapply (etcdmain.DataDir.own_whole R c.dd 1 (1 : Qp).half (1 : Qp).half jd (.own 1) (.except []) h
      (by change _ ∉ _; simp) (by change _ ∉ _; simp)).1
    rw [Qp.half_add_half]
    iframe Hn Hp Hcp
  iintro HD
  icases (etcdmain.DataDir.own_whole R c.dd 1 (1 : Qp).half (1 : Qp).half jd (.own 1) (.except []) h
    (by change _ ∉ _; simp) (by change _ ∉ _; simp)).2 $$ HD with ⟨Hp, Hcp, Hn⟩
  rw [Qp.half_add_half]
  iunfold RD0U
  iexists R, jd, h
  iframe Htl Hn Hos Hab Hsi Hp Hcp
  ipureintro; exact ⟨hR, hset, hin, hm⟩

end bridge

section identify
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [main_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`identifyDataDirOrDie` on the data directory at rest** (`X`: `RestDBw …`, `RestDBwFN …` or `RD0U …` in the
generation `hG`, each by its lemma above, `hX`): it returns `member` or `empty`, and `X` is as it was. -/
theorem identify_rest (dd : GoString) (X : IProp GF) (P : etcdmain.DataDir → Prop) :
    etcdmain.identifyDataDirOrDie.spec (GF := GF) (hG := hG) →
    (X ⊢ ∃ (R : Roots) (qc : Qp) (jd : Ino) (D : etcdmain.DataDir),
      ⌜(dd, jd) ∈ R ∧ restDataDir jd D ∧ D.hasProxy = false ∧ P D⌝ ∗
      osInv ∗ osSharedInv R ∗ D.own R dd qc ∗
      (D.own R dd qc -∗ X)) →
    ∀ lg : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
        etcdmain.dirTypesInit ∗ zapLoggerOk lg ∗ X }}
      (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.identifyDataDirOrDie)) (Val #lg)) (Val #dd))
    {{ (D : etcdmain.DataDir), RET #D.type; ⌜P D ∧ (D.type = go!"member" ∨ D.type = go!"empty")⌝ ∗ X }} := by
  intro hspec hX lg
  iintro %Φ ⟨#H1, #H2, #H3, #H4, HX⟩ HΦ
  icases hX $$ HX with ⟨%R, %qc, %jd, %D, %hD, #Hos, #Hsi, HD, Hb⟩
  iapply hspec lg dd R qc D $$ [HD]
  · iframe HD; iframe #
  inext
  iintro ⟨HD, -⟩
  iapply HΦ $$ %D
  isplitr
  · ipureintro
    refine ⟨hD.2.2.2, ?_⟩
    rcases hD.2.1 with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩
    · exact .inr h
    · exact .inl h
  iapply Hb $$ HD

end identify

end Skel
end etcd_dist
end EtcdGrove
end Perennial
