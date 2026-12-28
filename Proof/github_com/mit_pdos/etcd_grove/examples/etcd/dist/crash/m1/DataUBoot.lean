/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: `bootstrapSnapshot` at a first start, the made-directory step** (port of the archive's
`dataSnapStepS`, origin/d4-hsc-integ `robust/DataSnapLend.lean`, onto `DataU.lean`'s code side `dataCodeFxU`).
Go (fork `ffcd2bf6e`): `bootstrapSnapshot` (`bootstrap.go:210-257`) calls `TouchDirAll(cfg.SnapDir())`
(`client/pkg/fileutil/fileutil.go:49-84`): with `member/snap` absent, `os.MkdirAll`, then `syncDir` of `member`
(`:80-84`), which commits every entry logged so far (D31), then the probe `snap/.touch` (`IsDirWriteable`, `:36-45`);
the three `RemoveMatchFile`s remove nothing; `snap.New` returns the snapshotter.

The developer-level fact: when `bootstrapSnapshot` returns at a first start, `member` and `member/snap` exist durably
(both `mkdir`s and everything before them committed by the parent syncs), the snapshot directory holds only `db` (if
anything) and is governed from now on by its invariant. Here: the data and member directories' claims split at
`member`/`snap` (`dataPrepMU`, `dataPrepSU`), a log bound past their entries taken (`osNames_next`, D31's `nl`), the
call made at `.lent` with the store's lends (`dataMkLendSU`), the store's return (`dataReturnSU`), and code's side
rebuilt at the made row: code's `.only` claims discarded into the durable spine, its `.except` halves kept.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapPre

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

section pure
variable [GooseExts]

/-- A claim split at `x`: its value at `x`, at the crash keeping everything, is the `.only` part's current entry. -/
theorem split_val_onlyU {j : Ino} {x : GoString} {h1 h2 : NamesH} (hc : HistCoh h1 j (.only [x])) :
    (DirCl.split x h1 h2).val j (fun _ => True) x = h1.cur !! x := by
  simp only [DirCl.val, ↓reduceIte]
  exact hc.2 (fun _ => True) (fun _ _ => trivial) x (by simp [NameSet.Mem])

/-- `member`'s claims split at `snap`: `.touch` is the rest's. -/
theorem splitS_val_touch (j : Ino) (K : Nat → Prop) (h1 h2 : NamesH) :
    (DirCl.split go!"snap" h1 h2).val j K go!".touch" = h2.valAfter j K go!".touch" := by
  simp only [DirCl.val]
  exact if_neg (by decide)

/-- **A name whose claim's entries are all below `n` is left as it is now** by every crash keeping the entries below
`n`. -/
theorem crashLeaves_allBelowU {h : NamesH} {j : Ino} {b : GoString} {P : Option Node → Prop} {n : Nat}
    (hc : HistCoh h j (.only [b])) (hb : ∀ xe ∈ h.ents, xe.1 < n) (hp : P (h.cur !! b)) :
    CrashLeaves h j b P n := by
  intro K hK
  have e : h.valAfter j K b = h.valAfter j (fun _ => True) b :=
    valAfter_congr_wS h j b K _ (fun y e E hy _ => ⟨fun _ => trivial, fun _ => hK (y, e, E) hy (hb _ hy)⟩)
  rw [e, hc.2 (fun _ => True) (fun _ _ => trivial) b (by simp [NameSet.Mem])]
  exact hp

end pure

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The durable spine `member/snap` from discarded claims** (the archive's `codeSpine_disc`). -/
theorem codeSpineDiscU (jd jm js : Ino) (h1 h2 : NamesH) (n : Nat)
    (hc1 : h1.cur !! go!"member" = some (.dir jm)) (hc2 : h2.cur !! go!"snap" = some (.dir js))
    (hl1 : CrashLeaves h1 jd go!"member" (· = some (.dir jm)) n)
    (hl2 : CrashLeaves h2 jm go!"snap" (· = some (.dir js)) n) :
    ⊢ osCommitLb (GF := GF) n -∗ osNames jd (.only [go!"member"]) DFrac.discard h1 -∗
      osNames jm (.only [go!"snap"]) DFrac.discard h2 -∗
      osSpineDur jd [go!"member", go!"snap"] js := by
  iintro #Hlb #H1 #H2
  rw [osSpineDur_cons]
  iexists h1, jm
  iframe H1
  isplitr
  · ipureintro; exact hc1
  isplitr
  · iunfold nameCrash; iexists n; iframe Hlb; ipureintro; exact hl1
  rw [osSpineDur_cons]
  iexists h2, js
  iframe H2
  isplitr
  · ipureintro; exact hc2
  isplitr
  · iunfold nameCrash; iexists n; iframe Hlb; ipureintro; exact hl2
  rw [osSpineDur_nil]
  ipureintro; rfl

theorem dataCallCU_madeI (g : DataGU) (c : DataNU) (ms : DataSub) (h : DataSub.snapMade ms = true) (q : Qp) :
    osCallPerm (GF := GF) (callKey g.R c.dd) q ⊢ dataCallCU g c ms := by
  unfold dataCallCU; rw [h]; simp only [↓reduceIte]
  iintro H; iexists q; iexact H

theorem dataSnapInvCU_madeI (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (ms : DataSub)
    (h : DataSub.snapMade ms = true) (γk : GName) :
    snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗ dataPin g.γps γk ∗ snapHandleU c img g γk ⊢
      dataSnapInvCU (GF := GF) c img g ms := by
  unfold dataSnapInvCU; rw [h]; simp only [↓reduceIte]
  iintro ⟨H1, H2, H3⟩; iframe H1; iexists γk; iframe H2 H3

theorem dataSnapInvCU_madeE (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (ms : DataSub)
    (h : DataSub.snapMade ms = true) :
    dataSnapInvCU (GF := GF) c img g ms ⊢
      snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗
        ∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk := by
  unfold dataSnapInvCU; rw [h]; simp only [↓reduceIte]; exact .rfl

/-- **Code's copy of the snapshot directory's open handle and of the store's pin with its handle**, at a made row. -/
theorem dataCodeFxU_snapE (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU)
    (x : Ino × DirCl × DataSub × backend.Data) (h : DataSub.snapMade x.2.2.1 = true) :
    dataCodeFxU (GF := GF) c img g x ⊢ dataCodeFxU c img g x ∗
      snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗
        ∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk := by
  iintro Hc
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd, %J, %i0, Hv, Hp, Hcp, Hk, %hx, Hnc, Hdr, Hrc, Hdb, Ht, Hm, #Hsi⟩
  ihave #Hsi2 := dataSnapInvCU_madeE c img g _ h $$ Hsi
  icases Hsi2 with ⟨#Hinv, %γk, #Hpin, #Hh⟩
  isplitl [Hv Hp Hcp Hk Hnc Hdr Hrc Hdb Ht Hm]
  · iunfold dataCodeFxU
    iexists jd, J, i0
    iframe Hv Hp Hcp Hk Hnc Hdr Hrc Hdb Ht Hm Hsi
    ipureintro; exact hx
  iframe Hinv
  iexists γk
  iframe Hpin Hh

/-- (D4, the first start's `.lent` step) **`bootstrapSnapshot` at a row naming `member` but not `member/snap`**: code's
side at that row (`dataCodeFxU`) gives the snapshotter and code's side at a row naming `member/snap` (made). -/
theorem dataBootSnapLentU [FsNoErrAll] (hBS : bootstrapSnapshot.specLent (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (g : DataGU) (γd : GName) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (Dd : backend.Data)
    (hD : cd.val jd (fun _ => True) go!".touch" = none) (hM : cm.val jm (fun _ => True) go!".touch" = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗
        dataCodeFxU c img g ((jd, cd, (some (jm, cm, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        ∃ x' : Ino × DirCl × DataSub × backend.Data, ⌜DataSub.snapMade x'.2.2.1 = true⌝ ∗
          dataCodeFxU c img g x' }} := by
  rw [← hdd]
  iintro %Φ ⟨#Hpkg, #Hlg, #Hs, Hc⟩ HΦ
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfs⟩
  obtain ⟨-, hfit⟩ := hfs
  iunfold dataHU at HH
  icases HH with ⟨#Hos, #Hab, #Hsi, -⟩
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd', %Jv, %iv, Hvw, Hp, Hcp, Hk, %hx, -, Hdr, Hrc, -, HtD, HtM, -⟩
  obtain ⟨hjd, -⟩ := hx
  dsimp only at hjd
  subst jd'
  ihave Hcp := (dataCallCU_noSnap g c (some (jm, cm, none) : DataSub) rfl).1 $$ Hcp
  ihave Hrc := (dataRowCU_noSnap ((jd, cd, (some (jm, cm, none) : DataSub), Dd) :
    Ino × DirCl × DataSub × backend.Data) rfl).1 $$ Hrc
  iunfold dataRowC at Hrc
  icases Hrc with ⟨Hcd, Hcm⟩
  ihave #Hpin0 : dataPinCU (GF := GF) g (some (jm, cm, none) : DataSub) $$ []
  · iapply dataPinCU_noSnap g _ rfl
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  -- the data directory's claims split at `member`, the member directory's at `snap`
  imod dataPrepMU c img g γd Jv iv jd cd (some (jm, cm, none)) Dd $$ Hs Hpin0 Hnc Hvw Hdr Hcd
    with ⟨Hnc, Hvw, %h1, %h2d, Hdr, Hm1, Hed, %hpre⟩
  obtain ⟨hR, hcl, hlen, -, hdir, hval⟩ := hpre
  have hmj := hdir jm cm none rfl
  imod dataPrepSU c img g γd Jv iv jd (DirCl.split go!"member" h1 h2d) jm cm Dd $$ Hs Hnc Hvw Hdr Hcm
    with ⟨Hnc, Hvw, %hm, %h2, Hdr, Hsn, Hem, %hpre2⟩
  obtain ⟨hsnone, -, htm', -, -, -, -⟩ := hpre2
  -- (D31) a log bound past the three claims' entries
  imod Fs.osNames_histCoh g.R jd (.only [go!"member"]) _ h1 CoPset.subseteq_top $$ Hsi Hm1 with ⟨Hm1, %hc1⟩
  imod Fs.osNames_histCoh g.R jd (.except [go!"member"]) _ h2d CoPset.subseteq_top $$ Hsi Hed with ⟨Hed, %hc2⟩
  imod Fs.osNames_histCoh g.R jm (.except [go!"snap"]) _ h2 CoPset.subseteq_top $$ Hsi Hem with ⟨Hem, %hc3⟩
  imod Fs.osNames_next g.R jd (.only [go!"member"]) _ h1 CoPset.subseteq_top $$ Hsi Hm1 with ⟨Hm1, #Hl1⟩
  imod Fs.osNames_next g.R jd (.except [go!"member"]) _ h2d CoPset.subseteq_top $$ Hsi Hed with ⟨Hed, #Hl2⟩
  imod Fs.osNames_next g.R jm (.except [go!"snap"]) _ h2 CoPset.subseteq_top $$ Hsi Hem with ⟨Hem, #Hl3⟩
  ihave #Hl12 := Fs.osLogLb_max h1.next h2d.next $$ [Hl1 Hl2]
  · iframe Hl1 Hl2
  ihave #Hnl := Fs.osLogLb_max (max h1.next h2d.next) h2.next $$ [Hl12 Hl3]
  · iframe Hl12 Hl3
  -- the path to `member` (a quarter of code's claim on it) and its call permission
  imod Fs.osPathS_root g.R c.dd jd (DFrac.own (1 : Qp).half.half) hR CoPset.subseteq_top $$ Hsi with Hpq
  icases (osNames_quarters jd (.only [go!"member"]) h1).1 $$ Hm1 with ⟨Hma, Hmb⟩
  icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd 1 $$ Hpq Hcp with ⟨Hpq, Hcp⟩
  ihave HpM := Fs.osPathS_child g.R c.dd go!"member" (DFrac.own (1 : Qp).half.half) jd jm h1 nameOk_memberT hmj
    $$ Hpq Hma
  ihave #HLm := dataMkLendSU c img g γd jd (DirCl.split go!"member" h1 h2d) jm h2 Dd Jv iv $$ Hs
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  icases osPathS_cleanAbsT g.R c.dd _ jd $$ Hp with ⟨Hp, %hclA⟩
  have hlen' : c.dd.length < 2 ^ 60 := by omega
  have hS1 := hBS cfg g.R jm (1 : Qp).half.half hm none (max (max h1.next h2d.next) h2.next)
      (1 : Qp).half (1 : Qp).half (dataLdSU g jd (DirCl.split go!"member" h1 h2d) jm h2 Dd Jv iv)
      (dataLdJSU g jd (DirCl.split go!"member" h1 h2d) jm h2 Dd Jv iv) (hdd ▸ hlen')
    (show DirFits cfg.DataDir' from hdd ▸ hfit)
  simp only [backend.onFs_eq] at hS1
  rw [← hdd, WalFs.join_child hclA nameOk_memberT] at hS1
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS1 $$ [HpM Hcp Hsn Hdr Hvw] as %ss ⟨#Hss, %hm', %js, %hs, %n, %hpost, -, -, -, HpM, HcpM, Hsn, -,
      Hjs, HLdJ, #Hlb⟩
  · iframe HpM Hcp Hsn
    iframe #
    isplitr
    · ipureintro; exact Qp.half_add_half 1
    isplitl [Hdr Hvw]
    · iunfold dataLdSU; ileft; iframe Hdr Hvw
    isimp only [bootSnapPre]
    ipureintro; exact hsnone
  obtain ⟨hJ1, -, hle, hnl, -, hC1, hJt, hJo, hJdb⟩ := hpost
  have hw : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n := hC1 trivial
  have hJdb' : hs.cur !! go!"db" = none := hJdb
  have hcur : ∀ b, b ≠ go!"db" → hs.cur !! b = none := by
    intro b hbd
    cases hb : hs.cur !! b with
    | none => rfl
    | some v =>
      have hm0 := hJo b (by rw [hb]; rfl)
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm0
      rcases hm0 with hm0 | hm0
      · rw [hm0, hJt] at hb; cases hb
      · exact absurd hm0 hbd
  iintro Hnc
  imod Fs.osNames_histCoh g.R jm (.only [go!"snap"]) _ hm' CoPset.subseteq_top $$ Hsi Hsn with ⟨Hsn, %hc4⟩
  -- the snapshot directory's path (an eighth of the member path and of `snap`'s claim) and call permission
  have hsC := (Fs.osCallPerm_split (GF := GF) (callKey g.R (child c.dd go!"member")) (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ HcpM with ⟨Hck, Hcs⟩
  icases Fs.osCallPerm_child g.R (child c.dd go!"member") go!"snap" _ jm (1 : Qp).half $$ HpM Hcs with ⟨HpM, Hcs⟩
  have hsP := (Fs.osPathS_frac (GF := GF) g.R (child c.dd go!"member") (1 : Qp).half.half.half
    (1 : Qp).half.half.half jm).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ HpM with ⟨HpA, -⟩
  icases (osNames_quarters jm (.only [go!"snap"]) hm').1 $$ Hsn with ⟨Hsn, Hsq⟩
  have hsN := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half.half.half (1 : Qp).half.half.half
    hm').1
  rw [Qp.half_add_half] at hsN
  icases hsN $$ Hsq with ⟨HsA, HsB⟩
  ihave HpS : osPathS g.R (config.snapDirOf c.dd) (DFrac.own (1 : Qp).half.half.half) js $$ [HpA HsA]
  · rw [snapDirOf_child2 hcl]
    iapply Fs.osPathS_child g.R (child c.dd go!"member") go!"snap" _ jm js hm' bootSnap.nameOk_snap hJ1 $$ HpA HsA
  ihave HcS : osCallPerm (callKey g.R (config.snapDirOf c.dd)) (1 : Qp).half $$ [Hcs]
  · rw [snapDirOf_child2 hcl]; iexact Hcs
  -- the store's return
  have hnext : ∀ (h : NamesH) (j : Ino) (N : NameSet), HistCoh h j N → h.next ≤ n →
      ∀ y e E, (y, e, E) ∈ h.ents → y < n :=
    fun h j N hc hle y e E he => Nat.lt_of_lt_of_le (hc.1 (y, e, E) he) hle
  have hn1 : h1.next ≤ n := by omega
  have hn2 : h2d.next ≤ n := by omega
  have hn3 : h2.next ≤ n := by omega
  have hcd : ∀ c ∈ (DirCl.split go!"member" h1 h2d).hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n := by
    intro c hc
    simp only [DirCl.hs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
    rcases hc with rfl | rfl
    · exact hnext _ _ _ hc1 hn1
    · exact hnext _ _ _ hc2 hn2
  imod dataReturnSU c img g γd jd (DirCl.split go!"member" h1 h2d) jm h2 Dd Jv iv js hs hm' n (1 : Qp).half.half
      (1 : Qp).half.half.half (1 : Qp).half hfit hcd (hnext _ _ _ hc3 hn3) (hnext _ _ _ hc4 hle) hw hcur
    $$ Hs Hnc Hos Hlb HLdJ Hjs Hsn HpS HcS with ⟨Hnc, Hvw, -, %γk, #Hpin, #Hh, #HinvH, Hdr, Hdb⟩
  -- code's halves of `member` and `snap` discarded into the durable spine
  imod crashK.osNames_persist jd (.only [go!"member"]) _ _ $$ Hmb with #Hd1
  imod crashK.osNames_persist jm (.only [go!"snap"]) _ _ $$ HsB with #Hd2
  ihave #Hsp := codeSpineDiscU jd jm js h1 hm' n hmj hJ1
    (crashLeaves_allBelowU hc1 (fun xe hxe => Nat.lt_of_lt_of_le (hc1.1 xe hxe) hn1) hmj)
    (crashLeaves_allBelowU hc4 (fun xe hxe => Nat.lt_of_lt_of_le (hc4.1 xe hxe) hle) hJ1) $$ Hlb Hd1 Hd2
  -- the data directory's call permission back (half of it)
  imod Fs.osPathS_root g.R c.dd jd DFrac.discard hR CoPset.subseteq_top $$ Hsi with #HpdD
  icases Fs.osCallPerm_unchild g.R c.dd go!"member" _ jd (1 : Qp).half $$ HpdD Hck with ⟨-, Hck⟩
  imodintro
  iframe Hnc
  iapply HΦ
  iframe Hss
  iexists ((jd, DirCl.split go!"member" h1 h2d, (some (jm, DirCl.split go!"snap" hm' h2,
    some (js, hs.restrict js (.only [go!"db"]))) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
  isplitr
  · ipureintro; rfl
  iunfold dataCodeFxU
  iexists jd, Jv, iv
  iframe Hvw Hp Hk Hdr
  isplitl [Hck]
  · iapply dataCallCU_madeI g c _ rfl (1 : Qp).half $$ Hck
  isplitr
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro jm0 cm0 ss0 he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨by rw [split_val_onlyU hc1]; exact hmj, ?_⟩
    intro js0 hs0 he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [split_val_onlyU hc4]; exact hJ1
  isplitr
  · iexists n
    iframe Hlb
    ipureintro
    intro jm0 cm0 js0 hs0 he xe hxe b hb hwr
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨xe', hxe', e1, e2, -⟩ := bootSnap.ents_of_restrict hxe
    rw [← e1]
    exact hw xe' hxe' b hb (e2 ▸ hwr)
  isplitl [Hed Hem]
  · iunfold dataRowCU
    iexists h1, h2d, hm', h2
    iframe Hed Hem Hsp
    ipureintro
    refine ⟨rfl, rfl, ?_, by rw [htm']; exact hM⟩
    rw [← hc2.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (by simp [NameSet.Mem]), ← splitM_val_touch jd _ h1,
      hval]
    exact hD
  isplitl [Hdb]
  · iunfold dataDbClaimCU; iexact Hdb
  isplitl [HtD]
  · dsimp only
    rw [hval]
    iexact HtD
  isplitl [HtM]
  · iunfold dataMTouchU at HtM
    simp only [dataMTouchU]
    rw [splitS_val_touch, hc3.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (by simp [NameSet.Mem]), htm']
    iexact HtM
  iapply dataSnapInvCU_madeI c img g _ rfl γk
  iframe HinvH Hpin Hh

end iris

section fsne
variable [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}

/-- The file system's no-error premise at the instances in scope, from the program's file extension (`theFs`, the
store's `dataHU` fact). -/
theorem fsNoErrAll_of_theFsU [S : ExtSemantics fsExt] [FsSemOk] [has : HasExt fsExt] {cx : FsCtx GF}
    (h : theFs GF = some cx) : @FsNoErrAll S := by
  obtain ⟨S1, ok1, h1, ne1⟩ := cx
  have hS : S1 = S := h1.sem_eq.symm.trans has.sem_eq
  subst hS
  exact ne1

end fsne

section top
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]


/-- **`dataU.bootstrapSnapshot.spec` at the realization `FDU`** (row D4; `bootstrap.go:69`, `bootstrapSnapshot`,
`:210-257`). Code's side after `TouchDirAll(member)` (`isDataStoreUM`): at a row naming `member` without `member/snap`,
the `.lent` step (`dataBootSnapLentU`: the directory made, its invariant allocated, the pin set); a row naming
`member/snap` is excluded (bsnap, 2026-12-11: `isDataStoreUM` is before `bootstrapSnapshot`); at the spine arm (a
crashed first start's `member/snap`), `bootstrapSnapshot`'s `.restart` mode over the snapshot directory's prefix
`snapDirPre` only (the `.restart` arm's `bootstrapSnapDirClean.spec` route, not the open handle's). The snapshotter's
`snapU` from code's copy of the pin with its handle. Over `bootstrapSnapshot.specPre` (bsnap: the `.lent` triples and
the prefix's `.restart`, proved without `bootstrapSnapDirCleanOpen.spec` by `bootstrapSnapshot.wp_proofPre`). -/
theorem dataU.bootstrapSnapshot_holdsPre [go.BasicIntoValInj] (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir')
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapSnapshot.specPre (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.bootstrapSnapshot.spec (FDU c imgF p lim L) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd
  simp only [FDU]
  generalize imgF L = img
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreUM at Hst
  icases Hst with ⟨%g, %hg, #Hs, Hpre⟩
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfs⟩
  obtain ⟨-, hfit⟩ := hfs
  iunfold dataHU at HH
  icases HH with ⟨-, #Hab, -, -, -, -, %hcx⟩
  obtain ⟨cx, hcx⟩ := hcx
  haveI := fsNoErrAll_of_theFsU hcx
  have hlen' : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hS1 := hspec.2 cfg c.γsd img (snapRmM g.γrm) iprop(emp) hlen'
  simp only [backend.onFs_eq] at hS1
  rw [← hdd] at hS1
  iunfold dataCodePreUM at Hpre
  icases Hpre with ⟨(⟨%x, %hxm, Hfx⟩ | Hfs), Hfin, Hct, Hcq, Hrm⟩
  · obtain ⟨jd, cd, ms, Dd⟩ := x
    obtain ⟨⟨jm, cm, ss, hms⟩, hD, hM, hsm⟩ := hxm
    dsimp only at hms hsm
    subst hms
    rcases ss with _ | ⟨js, hs⟩
    · -- `member` without `member/snap`: the `.lent` step
      have hL := dataBootSnapLentU hspec.1 c img cfg hdd g γd jd cd jm cm Dd hD (hM jm cm none rfl)
      rw [← hdd] at hL
      wp_apply hL $$ [Hfx] as %ss ⟨#Hss, %x', %hmade, Hfx'⟩
      · iframe Hz Hs Hfx
      icases dataCodeFxU_snapE c img g x' hmade $$ Hfx' with ⟨Hfx', -, %γk, #Hpin, #Hh⟩
      iapply HΦ
      isplitl [Hfx' Hfin Hct Hcq Hrm]
      · iunfold isDataStoreUS
        iexists g
        isplitr; · ipureintro; exact hg
        iframe Hs
        iunfold dataCodePreUS
        iframe Hfin Hct Hcq Hrm
        ileft; iexists x'; iframe Hfx'; ipureintro; exact hmade
      · iunfold snapU
        iexists g
        isplitr; · ipureintro; exact hg
        iframe Hs Hss
        iexists γk; iframe Hpin Hh
    · -- `member/snap` made: excluded before `bootstrapSnapshot` (bsnap: `isDataStoreUM`'s row has `snapMade = false`)
      simp [DataSub.snapMade] at hsm
  · -- the spine arm: the `.restart` mode over the prefix (`snapDirPre`: the proved `bootstrapSnapDirClean.spec`)
    iunfold dataCodeFSUT at Hfs
    icases Hfs with ⟨%jd, %J, %i0, Hv, Hp, ⟨%jm, %js, %hd, %hm, %hs, %Dd, #Hsp1, #HsM, Hed, Hem, Hdb, Hdr, Hnc0, HT⟩,
      Hcp, Hk, #Hph⟩
    iunfold dataFSTouchUM at HT
    icases HT with ⟨Hsd, %ht⟩
    icases Hph with ⟨%γk, #Hpin, #Hh⟩
    iapply (wp_ncfupd_post (G := G) (L := Robust.atCtxD L) _ _ rfl)
    wp_apply hS1 $$ [Hsd] as %ss ⟨#Hss, #HinvH, Hall, -⟩
    · iframe Hz Hab Hsd
    iintro Hnc
    -- a crash-mode member's directory is kept open for good (`snapDirInvL`)
    imod snapDirAll_kept c.γsd ⊤ $$ Hall with #Hkpt
    ihave #HinvH : snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) $$ []
    · iunfold snapDirInvL; iframe HinvH Hkpt
    imodintro
    iframe Hnc
    iapply HΦ
    isplitl [Hv Hp Hsp1 HsM Hed Hem Hdb Hdr Hnc0 Hcp Hk Hfin Hct Hcq Hrm]
    · iunfold isDataStoreUS
      iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs
      iunfold dataCodePreUS
      iframe Hfin Hct Hcq Hrm
      iright
      iunfold dataCodeFSUT
      iexists jd, J, i0
      iframe Hv Hp Hcp Hk
      isplitl [Hed Hem Hdb Hdr Hnc0]
      · iexists jm, js, hd, hm, hs, Dd
        iframe Hsp1 HsM Hed Hem Hdb Hdr Hnc0
        iunfold dataFSTouchUS
        iframe HinvH; ipureintro; exact ht
      iexists γk; iframe Hpin Hh
    · iunfold snapU
      iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs Hss
      iexists γk; iframe Hpin Hh

/-- **`dataU.bootstrapSnapshot.spec` at the realization `FDU`** over the full `bootstrapSnapshot.spec`
(`dataU.bootstrapSnapshot_holdsPre` through `bootstrapSnapshot.specPre_of`). -/
theorem dataU.bootstrapSnapshot_holds [go.BasicIntoValInj] (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir')
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapSnapshot.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.bootstrapSnapshot.spec (FDU c imgF p lim L) cfg :=
  dataU.bootstrapSnapshot_holdsPre c imgF p lim L cfg hdd
    (bootstrapSnapshot.specPre_of (hG := ⟨G, Robust.atCtxD L⟩) hspec)

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
