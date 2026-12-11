/- Lean-first (no Rocq counterpart).

**`BtFData.ok` at the real data store** (#92, the d4-hSC lead's plan of 2026-12-10; etcd-grove-d4 hSC helper btfs): the
data side's laws at `btfDataC P` (`BtFInst.lean`), assembled from the instance's lemmas:

- `hPm`, `hPre`, `hmd`: `btfDataC_hPm`, `btfDataC_hPre`, `btfDataC_hmd` (`BtFInst.lean`);
- `hTD`, `hTM`: `btfDataC_hTD`/`btfDataC_hTM` (`BtFTouch.lean`) over `fileutil.TouchDirAll.spec`, at `P.Fd = btfFdX ∗ E`
  and an `Fsn` that `dataFsnM ∗ dataOpenTok` and the rest `E` give;
- `hNoWal`: `btfDataC_noWal` over code's rows with no removal (`btfKeepR.law P.R0 P.R`);
- `hBEx`: `btfDataC_hBEx` (`BtFDataC.lean`) over `bootstrapBackend.existHalf.law`, `P.R` lending `Exist`'s rows
  `btfRowsX`;
- `hOpen`, `hPath`: `btfDataC_hOpen`/`btfDataC_hPath` (bopen's `btfOpenR`/`btfPathR`), `P.R` giving the open's rows
  `btfRowsR`.

- `hSS` (the snapshot step `bootstrapSnapshot`): `btfDataC_hSS` over hss7's `dataSnapStepS_fsnM` (`DataSnapLend.lean`),
  at the concrete rows (`btfDataC_okC`), with the open's inputs `btfOpenE` (with `d.pend = none` and the data
  directory's fit) from `Fsn`'s rest `E` (P15, held for E: until the open's resources have a source, `E` is a
  parameter, `hE`).

At the concrete rows (`btfDataC_okC`) no field stays a hypothesis; what is left are named hypotheses of the theorem:
- `hFd` is the identity on `dataCodeF`'s two arms (`Fd = (btfFdX ∨ btfFdS) ∗ btfE`), the rest `btfE` from `hFd`'s
  inputs (#92 F14, E OK 7618348864: code's first payload's input `cl.Rk0`, the client's step and fresh laws and the data
  directory's fit, all from `bootFirstS`), which gives the open's inputs `btfOpenE` (`btfE_hE`);
- the spine arm (item 4, a crashed first start's `member/snap`, `dataCodeFS`): the two touches `hTDs`/`hTMs` (their lend
  from the leftover body `dataFirstLeft` needs code's spine side to tell `dataBodyAt .first`'s arms apart, hss7's design
  batch, a `DataRep` change for E) and the snapshot step `hSSs` (`dataSnapStepSS` to `Fx0`, whose spine arm is hss7's
  design).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFTouch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFDataC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataSnapLend

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section ok
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-- **`BtFData.ok (btfDataC P)`**: every law of the data side at the real store, from the instance's lemmas, given
`TouchDirAll`'s and `existHalf`'s specs, the shape of `P`'s fields (`Fd`, `Fsn`, the rows `R0`/`R`, `xb`), and the two
fields not yet proved at the instance (`hFd`, `hSS`; see the module's docstring). -/
theorem btfDataC_ok (P : BtFDataP GF)
    (E : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF)
    (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (hFdE : ∀ cfg dc cl g γt d, P.Fd cfg dc cl g γt d =
      iprop((btfFdX dc cl g γt d ∨ btfFdS dc cl g γt d) ∗ E cfg dc cl g γt d))
    (hFdT : ∀ cfg dc cl g γt d, P.Fd' cfg dc cl g γt d =
      iprop((btfFdT dc cl g γt d ∨ btfFdST dc cl g γt d) ∗ E cfg dc cl g γt d))
    (hFsnE : ∀ cfg dc cl g γt d, P.Fsn cfg dc cl g γt d =
      iprop(((dataFsnM dc cl g γt d ∗ dataOpenTok cl g ∗ (Fs.osInv ∗ Fs.osAboveInv)) ∨ btfFsnS dc cl g γt d) ∗
        E cfg dc cl g γt d))
    (hTDs : ∀ cfg (c : DataN) cl g γt d (Fa : IProp GF), c.dd = cfg.DataDir' →
      bootFirstG.touchD.law cfg iprop(Fa ∗ btfFdS c cl g γt d) iprop(Fa ∗ btfFdST c cl g γt d))
    (hTMs : ∀ cfg (c : DataN) cl g γt d (Fa : IProp GF), c.dd = cfg.DataDir' →
      bootFirstG.touchM.law cfg iprop(Fa ∗ btfFdST c cl g γt d) Fa (btfFsnS c cl g γt d))
    (hRX : ∀ dc x d, P.R dc x d ⊢ btfRowsX dc x d ∗ (btfRowsX dc x d -∗ P.R dc x d))
    (hRR : ∀ dc x d, P.R dc x d ⊢ btfRowsR dc x d)
    (hK : btfKeepR.law P.R0 P.R)
    (hxb : ∀ cfg dc cl g γt d, P.xb cfg dc cl g γt d)
    (hFd : ∀ cfg dc cl g γt (a : WalA GF) (γnm γds : GName) (d : DataAbs), dc.dd = cfg.DataDir' → d.pend = none →
      Fs.DirFits dc.dd → (⊢ kbStepI cl.KBc cl.IC) → (⊢ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅)) →
      ⊢ (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
          iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) -∗
        isDataStore dc cl g γt -∗ dataCodeF dc cl g d -∗ cl.Rk0 ==∗ (btfDataC P).Fd cfg dc cl g γt d)
    (hSS : ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs)
      (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.snap.law cfg
        iprop((btfDataC P).Fsn cfg dc cl g γt d ∗ (btfDataC P).Pm X cl dc g γnm γhw γds ∗
          walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
            (token γtw) ∗
          walRWF γw γk γhw γhw2 w none)
        iprop((btfDataC P).Fx0 cfg dc cl g γt d ∗ walRWF γw γk γhw γhw2 w none)
        iprop((btfDataC P).Fr cfg dc cl g γt)) :
    BtFData.ok (btfDataC P) where
  hPm := btfDataC_hPm P
  hFd := hFd
  hTD := btfDataC_hTD hT P E hTDs hFdE hFdT
  hTM := btfDataC_hTM hT P E hTMs hFdT hFsnE
  hSS := hSS
  hNoWal := btfDataC_noWal P hK
  hBEx := btfDataC_hBEx P hEx hRX hxb
  hPre := btfDataC_hPre P
  hOpen := btfDataC_hOpen P hRR
  hmd := btfDataC_hmd P
  hPath := btfDataC_hPath P

/-- **Code's rows at the open's input, concrete** (a candidate for `P.R0 = P.R`): `Exist`'s rows `btfRowsX` (the
snapshot directory `J` and code's claim `h` on `db` that the row state `x` names, `db` naming nothing or a file,
nothing meaning the open's data is empty, the data directory fitting, code's half of the claim in `existHalf`'s form)
and the claim's facts `dataFPn J h` (the open's, `btfRowsR`). -/
def btfRowsC (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) : IProp GF :=
  iprop(∃ (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino) (h : Fs.NamesH),
    ⌜x.2.2.1 = some (jm, cm, some (J, h)) ∧ Fs.DirFits dc.dd ∧
      (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)) ∧
      (h.cur !! go!"db" = none → btfD0 d = ∅)⌝ ∗
    bootstrapBackend.existHalfPre (config.backendPathOf dc.dd) (.only [go!"db"]) J (1 : Qp).half h ∗
    □ dataFPn J h)

/-- `btfRowsC` gives the open's rows. -/
theorem btfRowsC_R (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) :
    btfRowsC (GF := GF) dc x d ⊢ btfRowsR dc x d := by
  unfold btfRowsC btfRowsR
  iintro ⟨%jm, %cm, %J, %h, %hx, Hp, #Hf⟩
  iexists jm, cm, J, h
  iframe Hp Hf
  ipureintro; exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩

/-- `btfRowsC` lends `Exist`'s rows: the row state names the claim, so the rows given back are at the same claim. -/
theorem btfRowsC_X (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) :
    btfRowsC (GF := GF) dc x d ⊢ btfRowsX dc x d ∗ (btfRowsX dc x d -∗ btfRowsC dc x d) := by
  unfold btfRowsC btfRowsX
  iintro ⟨%jm, %cm, %J, %h, %hx, Hp, #Hf⟩
  isplitl [Hp]
  · iexists jm, cm, J, h
    iframe Hp
    ipureintro; exact hx
  iintro ⟨%jm', %cm', %J', %h', %hx', Hp'⟩
  have he : (some (jm', cm', some (J', h')) : DataSub) = some (jm, cm, some (J, h)) := hx'.1.symm.trans hx.1
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  iexists jm', cm', J', h'
  iframe Hp' Hf
  ipureintro; exact hx'

private theorem ss_subDiff {A E M : CoPset} (h1 : A ⊆ E) (h2 : ∀ p, p ∈ A → p ∈ M → False) : A ⊆ E \ M := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨h1 p hp, fun hm => h2 p hp hm⟩

private theorem ss_nrootDisj (a b : String) (h : a ≠ b) :
    ∀ p, p ∈ (↑(nroot.@a) : CoPset) → p ∈ (↑(nroot.@b) : CoPset) → False :=
  fun p h1 h2 => ndot_ne_disjoint nroot h p ⟨h1, h2⟩

private theorem ss_memberN : (↑memberN : CoPset) ⊆ ((⊤ : CoPset) \ ↑dataN) \ ↑dataHN :=
  ss_subDiff (ss_subDiff CoPset.subseteq_top (ss_nrootDisj "etcdMemberPhase" "robustData" (by decide)))
    (ss_nrootDisj "etcdMemberPhase" "robustDataH" (by decide))

private theorem ss_walStoreN : (↑walStoreN : CoPset) ⊆ (((⊤ : CoPset) \ ↑dataN) \ ↑dataHN) \ ↑memberN :=
  ss_subDiff (ss_subDiff (ss_subDiff CoPset.subseteq_top (ss_nrootDisj "robustWalStore" "robustData" (by decide)))
    (ss_nrootDisj "robustWalStore" "robustDataH" (by decide)))
    (ss_nrootDisj "robustWalStore" "etcdMemberPhase" (by decide))

open Fs in
/-- (#92 hSS, etcd-grove-d4 hSC helper btfs3, 2026-12-11) **`hSS` at the real data store** (`BtFData.ok.hSS` at
`btfDataC P`), over hss7's `dataSnapStepS_fsnM` (`DataSnapLend.lean`): at `Fsn` the touches' output (`dataFsnM`, the
first open's token, the file system's invariants) beside a rest `E`, which gives, with the token, `d.pend = none`, the
data directory's fit and the open's inputs `btfOpenE` (the open's resources: P15, held for E; until then `E` is a
parameter). The snapshot map comes out of the member invariant at the pin's step (`compX_takeSnapMapG`, with the
member's fact `memberInvXs`, the WAL store and code's half of its state at a fresh phase, which `walRWF` gives and
takes back), and code's side after the return is `btfFx0`'s at the made row `x'`: `dataCodeFx0` with the committed
bound over the snapshot directory's claim, and the concrete rows `btfRowsC` (`Exist`'s claim on `db`, which names
nothing; the open's data `∅` by the body's tie `d.db.getD ∅ = ∅ ∨ d.pend = some ∅`; the claim's coherence, read off the
store's shared invariant, and its `db` writes below the bound). The rest `Fr` is the snapshot directory's invariant. -/
theorem btfDataC_hSS (hnf : backend.FsNoErrAll) (hBS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (P : BtFDataP GF)
    (E : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF)
    (hFsnE : ∀ cfg dc cl g γt d, P.Fsn cfg dc cl g γt d =
      iprop(((dataFsnM dc cl g γt d ∗ dataOpenTok cl g ∗ (Fs.osInv ∗ Fs.osAboveInv)) ∨ btfFsnS dc cl g γt d) ∗
        E cfg dc cl g γt d))
    (hE : ∀ cfg dc cl g γt d, dataOpenTok cl g ∗ E cfg dc cl g γt d ⊢
      ⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ btfOpenE cfg cl g)
    (hSSs : ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName)
      (w : WalAbs) (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.snap.law cfg
        iprop((btfFsnS dc cl g γt d ∗ E cfg dc cl g γt d) ∗ memberInvXs X cl dc g γnm γhw γds ∗
          walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
            (token γtw) ∗
          walRWF γw γk γhw γhw2 w none)
        iprop(((btfFx0 btfRowsC dc cl g γt d ∗ cl.Rk0) ∗ btfOpenE cfg cl g) ∗ walRWF γw γk γhw γhw2 w none)
        iprop(P.Fr cfg dc cl g γt))
    (hR0 : P.R0 = btfRowsC)
    (hFr : ∀ cfg dc cl g γt, snapDirInvH (config.snapDirOf dc.dd) dc.γd (dataImgG dc cl g) (dataRmG dc g) ⊢
      P.Fr cfg dc cl g γt) :
    ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs)
      (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.snap.law cfg
        iprop((btfDataC P).Fsn cfg dc cl g γt d ∗ (btfDataC P).Pm X cl dc g γnm γhw γds ∗
          walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
            (token γtw) ∗
          walRWF γw γk γhw γhw2 w none)
        iprop((btfDataC P).Fx0 cfg dc cl g γt d ∗ walRWF γw γk γhw γhw2 w none)
        iprop((btfDataC P).Fr cfg dc cl g γt) := by
  haveI := hnf
  intro cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw w d hdd
  simp only [btfDataC, hFsnE, hR0]
  iintro %Φ ⟨#Hpkg, #Hzl, ⟨HFsn, HE⟩, #Hpm, #Hws, Hrw⟩ HΦ
  icases HFsn with (⟨HF, Htok, #Hos, #Hab⟩ | HS)
  rotate_left
  · -- the spine arm (item 4): `hSSs`
    wp_apply (hSSs cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw w d hdd) $$ [HS HE Hrw] as %ss Hpost
    · iframe HS HE Hrw; iframe #
    iapply HΦ; iexact Hpost
  ihave HE := hE cfg dc cl g γt d $$ [Htok HE]
  · iframe Htok HE
  icases HE with ⟨%hpe, HRk, HoE⟩
  obtain ⟨hpn, hfit⟩ := hpe
  iunfold memberInvXs at Hpm
  icases Hpm with ⟨%Cm, %id, %γwf, %γt', %γrl, %KBs, -, %hXs, #Hmi⟩
  obtain ⟨hX, hsl⟩ := hXs
  subst hX
  iunfold walRWF at Hrw
  icases Hrw with ⟨Hγw, Hh1, Hh2, %hkf, Hk⟩
  obtain ⟨kf, hkf⟩ := hkf
  iunfold dataFsnM at HF
  icases HF with ⟨#Hds, %x, Hc, %hx⟩
  ihave #Hsi : iprop(osSharedInv dc.R) $$ []
  · iunfold isDataStore at Hds
    icases Hds with ⟨-, Hdh⟩
    iunfold dataH at Hdh
    icases Hdh with ⟨Hsi, -⟩
    iexact Hsi
  iapply wp_fupd
  wp_apply (dataSnapStepS_fsnM hBS cfg dc cl g γt d (ghostVar γw (1 : Qp).half w) hdd hfit) $$ [Hc Hγw]
  · iframe Hzl Hos Hab
    isplitl [Hc]
    · iunfold dataFsnM
      iframe Hds
      iexists x
      iframe Hc
      ipureintro; exact hx
    iintro %γk' Hnc Hn1 Hn2
    imod (compX_takeSnapMapG Cm id dc g γrl cl.C cl.KBnone KBs γwf γt' γnm γhw γds a γw γk γhw2 (token γtw) w kf hkf
        γk' _ ss_memberN ss_walStoreN hsl) $$ Hmi Hws Hnc Hγw Hn1 Hn2 with ⟨Hnc, Hγw, Hpin, Hmap⟩
    imodintro
    iframe Hnc Hγw Hpin Hmap
  iintro %ss ⟨Hss, Hhalf, Hγw, %γk', Hpin, Hsdi, Ha, Hγk, %jd, %Jv, %iv, Hv, HpD, HcD, %x', Hdr, %jm, %cm, %J, %h,
    %hx', ⟨%n, #Hlb, %hn⟩, HpJ, HcJ, Hn⟩
  obtain ⟨hxj, hxs, hdb, hgone⟩ := hx'
  imod osNames_histCoh dc.R J (.only [go!"db"]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hmem : (NameSet.only [go!"db"]).Mem go!"db" := by simp [NameSet.Mem]
  imodintro
  iapply HΦ
  iframe Hss Hhalf
  isplitr [Hsdi]
  rotate_left
  · iapply hFr; iexact Hsdi
  isplitr [Hγw Hh1 Hh2 Hk]
  rotate_left
  · iunfold walRWF
    iframe Hγw Hh1 Hh2 Hk
    ipureintro; exact ⟨kf, hkf⟩
  iframe HoE HRk
  iunfold btfFx0
  iframe Hds
  iexists x'
  isplitl [Ha Hγk Hv HpD HcD Hdr]
  · iunfold dataCodeFx0
    iframe Ha
    iexists jd, Jv, iv
    iframe Hv HpD HcD Hγk Hdr
    isplitr
    · ipureintro; exact hxj
    iexists n
    iframe Hlb
    ipureintro
    intro jm' cm' J' h' hx''
    have he : (some (jm, cm, some (J, h)) : DataSub) = some (jm', cm', some (J', h')) := hxs.symm.trans hx''
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, -, -, rfl⟩ := he
    exact hn
  isplitr
  · ipureintro; exact ⟨hpn, jm, cm, J, h, hxs⟩
  isplitl [HpJ HcJ Hn]
  · iunfold btfRowsC
    iexists jm, cm, J, h
    isplitr
    · ipureintro
      refine ⟨hxs, hfit, .inl hdb, fun _ => ?_⟩
      unfold btfD0
      rcases hgone with h0 | h0
      · exact h0
      · rw [hpn] at h0; cases h0
    isplitl [HpJ HcJ Hn]
    · simp only [bootstrapBackend.existHalfPre, backend.onFs_eq]
      icases HcJ with ⟨%qc, HcJ⟩
      iexists dc.R, config.snapDirOf dc.dd, go!"db", DFrac.discard, qc
      iframe Hos Hsi HpJ HcJ Hn
      ipureintro
      exact ⟨bootSnap.backendPathOf_child _, bootSnap.nameOk_db, hmem, config.pathFits_backendPathOf hfit,
        fun J' h' => by rw [hdb] at h'; cases h'⟩
    · imodintro
      iunfold dataFPn
      isplitr
      · ipureintro; exact hcoh
      iexists n
      iframe Hlb
      ipureintro
      exact fun xe hxe _ => Nat.lt_of_lt_of_le (hcoh.1 xe hxe) hn
  iexists γk'
  iexact Hpin

/-- (#92 F14, E OK 7618348864) **The rest `E` at the real store** (`btfDataC_okC`'s): the start's pure facts, code's
first payload's input `cl.Rk0` and the client's step and fresh laws, which `BtFData.ok.hFd` takes (from `bootFirstS`'s
pre and premises); the snapshot step reads the open's inputs `btfOpenE` off it (`btfE_hE`). Was a parameter `E` with
`hE0 : ⊢ |==> E` and `hE`, inconsistent at the lineage client `DataClF.at` (`Rk0 := False`). -/
def btfE (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (_g : DataG)
    (_γt : GName) (d : DataAbs) : IProp GF :=
  iprop(⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ kbStepI cl.KBc cl.IC ∗ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅))

/-- `btfE` with the open token gives the open's inputs (`btfDataC_hSS`'s `hE`). -/
theorem btfE_hE (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) :
    dataOpenTok cl g ∗ btfE cfg dc cl g γt d ⊢ ⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ btfOpenE cfg cl g := by
  unfold dataOpenTok btfE btfOpenE btfOpenRes
  iintro ⟨Ht, %hp, HR, #Hst, #Hfr⟩
  iframe Ht HR Hst Hfr
  ipureintro; exact hp

/-- **`BtFData.ok` at the concrete rows** (`P.R0 = P.R = btfRowsC`, `P.xb` trivial): `btfDataC_ok` with the rows'
hypotheses discharged. -/
theorem btfDataC_okC (P : BtFDataP GF) (hR0 : P.R0 = btfRowsC) (hR : P.R = btfRowsC)
    (hxb : ∀ cfg dc cl g γt d, P.xb cfg dc cl g γt d)
    (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (hFdE : ∀ cfg dc cl g γt d, P.Fd cfg dc cl g γt d =
      iprop((btfFdX dc cl g γt d ∨ btfFdS dc cl g γt d) ∗ btfE cfg dc cl g γt d))
    (hFdT : ∀ cfg dc cl g γt d, P.Fd' cfg dc cl g γt d =
      iprop((btfFdT dc cl g γt d ∨ btfFdST dc cl g γt d) ∗ btfE cfg dc cl g γt d))
    (hFsnE : ∀ cfg dc cl g γt d, P.Fsn cfg dc cl g γt d =
      iprop(((dataFsnM dc cl g γt d ∗ dataOpenTok cl g ∗ (Fs.osInv ∗ Fs.osAboveInv)) ∨ btfFsnS dc cl g γt d) ∗
        btfE cfg dc cl g γt d))
    (hTDs : ∀ cfg (c : DataN) cl g γt d (Fa : IProp GF), c.dd = cfg.DataDir' →
      bootFirstG.touchD.law cfg iprop(Fa ∗ btfFdS c cl g γt d) iprop(Fa ∗ btfFdST c cl g γt d))
    (hTMs : ∀ cfg (c : DataN) cl g γt d (Fa : IProp GF), c.dd = cfg.DataDir' →
      bootFirstG.touchM.law cfg iprop(Fa ∗ btfFdST c cl g γt d) Fa (btfFsnS c cl g γt d))
    (hnf : backend.FsNoErrAll) (hBS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hSSs : ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName)
      (w : WalAbs) (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.snap.law cfg
        iprop((btfFsnS dc cl g γt d ∗ btfE cfg dc cl g γt d) ∗ memberInvXs X cl dc g γnm γhw γds ∗
          walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
            (token γtw) ∗
          walRWF γw γk γhw γhw2 w none)
        iprop(((btfFx0 btfRowsC dc cl g γt d ∗ cl.Rk0) ∗ btfOpenE cfg cl g) ∗ walRWF γw γk γhw γhw2 w none)
        iprop(P.Fr cfg dc cl g γt))
    (hFr : ∀ cfg dc cl g γt, snapDirInvH (config.snapDirOf dc.dd) dc.γd (dataImgG dc cl g) (dataRmG dc g) ⊢
      P.Fr cfg dc cl g γt) :
    BtFData.ok (btfDataC P) :=
  btfDataC_ok P btfE hT hEx hFdE hFdT hFsnE hTDs hTMs (fun dc x d => by rw [hR]; exact btfRowsC_X dc x d)
    (fun dc x d => by rw [hR]; exact btfRowsC_R dc x d) (fun dc x d => by rw [hR0, hR]) hxb
    (fun cfg dc cl g γt a γnm γds d hdd hpn hfit hst hfr => by
      simp only [btfDataC, hFdE]
      iintro _ #Hs Hc HR
      ihave #Hst := hst
      ihave #Hfr := hfr
      imodintro
      isplitl [Hc]
      · iunfold dataCodeF at Hc
        icases Hc with (⟨%x, Hx, HxE⟩ | HS)
        · ileft; iunfold btfFdX; iframe Hs; iexists x; iframe Hx HxE
        · iright; iunfold btfFdS; iframe Hs HS
      · unfold btfE
        iframe HR Hst Hfr
        ipureintro; exact ⟨hpn, hfit⟩)
    (btfDataC_hSS hnf hBS P btfE hFsnE btfE_hE hSSs hR0 hFr)

end ok

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
