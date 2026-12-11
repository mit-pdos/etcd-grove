/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component, decision (c) of 2026-12-09: the WAL history lent to raft; branch
`robust-scaffold-rndur/2026-12-09`, not for landing).** The crash of a born WAL (`WalAbs.made md (c :: H) m`) whose
history `walHistH` raft's durable invariant (`rnDurInvK`) owns for the whole run: the store's born arm only lends it,
and gets it back at a crash through `rnDurK_crash.law`'s callback, which returns a prefix `Hs.take j` (`n ≤ j ≤ |Hs|`,
`n` the synced mark) of the history raft held then. The next generation's abstract state is recomputed from that
prefix (`walAbsOfHist`, `WalReads.lean`), not taken from the store's ghost state.

- `walRepC_ofK`: closed files at rest (`walFilesK ∗ walFilesH`, any history `Hc`) are `walRepC` at the state recomputed
  from `Hc` (`walAbsOfHist`), whether `Hc` is empty (not born) or not; at `Hc = []` the `walFilesH` stays outside
  (`walRepC`'s `[]` arm 2 has none: area D, code's), `walHRest`.
- `walBornC h W' md m Hc`: what a born WAL's crash leaves, the next generation's `walRepC` at the recomputed state of
  the kept prefix `Hc`, with `m ≤ |Hc|` (`m` the mark the store lent the history at: a born store, `m ≥ 1`, leaves a
  non-empty prefix, `absOf_walAbsOfHist`).
- **`walRepR_born_crash`**: from `walRep_crash`'s lent residue (the crash view, `walLentAt`, the next generation's lock
  token and call permission's half), the callback `rnDurK_crash.law` takes, at `Φ Hc _ := walBornC h W' md m Hc`.
- `walRepR_born_rnDurK` (its non-vacuity witness): the callback fits `rnDurK_crash.law`, which gives back a kept prefix
  `Hc` reading `σ` with `walBornC`, or `rnTakenK`.
- **`walRepR_closed_crash`**: the restart store's closed arm (`walClosedK`), from the crash view and the next
  generation's tokens, crashes to `walRepC` at a `walAbsCrash` successor (the synced mark `|Hs|`: the read history or,
  after the drop record, it or the dropped one).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What `walRepC` leaves outside at a history `Hc`** (area D's amendment, 2026-12-09): at `Hc = []`, the files'
code-held part `walFilesH a` (`walRepC`'s `[]` arm 2 has none: code holds it, in `walAreaTornAK`); otherwise nothing
(the saved arm holds it). -/
def walHRest (a : WalA GF) (Hc : WalHist) : IProp GF :=
  iprop(⌜Hc ≠ []⌝ ∨ walFilesH a)

/-- **Closed files at rest are the recomputed state's closed representation**: `walFilesK ∗ walFilesH` at a history
`Hc` with the metadata `md` are `walRepC` at `walAbsOfHist md Hc |Hc|` (`made md [] 0` when `Hc = []`), with
`walHRest a Hc` (the `walFilesH`, at `Hc = []`). -/
theorem walRepC_ofK (a : WalA GF) (md : WalMeta) (id cid : w64) (i : Nat) (σ : StorContents) (Hc : WalHist)
    (n : Nat) (hn : n = Hc.length) (hmd : md = walMetaEnc id cid) :
    walFilesK a id cid i σ Hc false ∗ walFilesH a ∗ (⌜Hc ≠ []⌝ ∨ walPreLone a) ⊢
      walRepC a (walAbsOfHist md Hc n) ∗ walHRest a Hc := by
  subst hn
  rcases Hc with _ | ⟨x, xs⟩
  · have e : walAbsOfHist md ([] : WalHist) ([] : WalHist).length = .made md [] 0 := by
      simp [walAbsOfHist, walReadsOf]
    rw [e]
    unfold walRepC walHRest
    dsimp only
    iintro ⟨HK, Hh, Hx⟩
    icases Hx with (%hne | #Hpl)
    · exact absurd rfl hne
    isplitl [HK]
    · isplitr
      · ipureintro; rfl
      iright
      iexists i, σ, id, cid
      iframe HK Hpl
      ipureintro; exact hmd
    iright; iexact Hh
  · obtain ⟨c, H, he⟩ := walAbsOfHist_cons md (x :: xs).length (List.cons_ne_nil x xs)
    have hr : c :: H = walReadsOf (x :: xs) := by
      simp only [walAbsOfHist] at he
      injection he with _ h2 _
      exact h2.symm
    rw [he]
    unfold walRepC walHRest
    dsimp only
    iintro ⟨HK, Hh, -⟩
    isplitl [HK Hh]
    · iexists i, σ, id, cid, (x :: xs)
      iframe HK Hh
      ipureintro
      exact ⟨hmd, rfl, hr⟩
    ileft; ipureintro; exact List.cons_ne_nil x xs

/-- **Closed files at rest with a row are `walRepCD`** (`walRepC_ofK` with the row at the files' history; at `Hc = []`
the row is dropped). -/
theorem walRepCD_ofK (a : WalA GF) (Pd : WalHist → IProp GF) (md : WalMeta) (id cid : w64) (i : Nat)
    (σ : StorContents) (Hc : WalHist) (n : Nat) (hn : n = Hc.length) (hmd : md = walMetaEnc id cid) :
    walFilesK a id cid i σ Hc false ∗ walFilesH a ∗ (⌜Hc ≠ []⌝ ∨ walPreLone a) ∗ Pd Hc ⊢
      walRepCD a Pd (walAbsOfHist md Hc n) ∗ walHRest a Hc := by
  subst hn
  rcases Hc with _ | ⟨x, xs⟩
  · have e : walAbsOfHist md ([] : WalHist) ([] : WalHist).length = .made md [] 0 := by
      simp [walAbsOfHist, walReadsOf]
    have hk := walRepC_ofK a md id cid i σ ([] : WalHist) ([] : WalHist).length rfl hmd
    rw [e] at hk
    rw [e]
    simp only [walRepCD]
    iintro ⟨HK, Hh, Hpl, -⟩
    iapply hk
    iframe HK Hh Hpl
  · obtain ⟨c, H, he⟩ := walAbsOfHist_cons md (x :: xs).length (List.cons_ne_nil x xs)
    have hr : c :: H = walReadsOf (x :: xs) := by
      simp only [walAbsOfHist] at he
      injection he with _ h2 _
      exact h2.symm
    rw [he]
    unfold walRepCD walHRest
    iintro ⟨HK, Hh, -, HP⟩
    isplitl [HK Hh HP]
    · iexists i, σ, id, cid, (x :: xs)
      iframe HK Hh HP
      ipureintro
      exact ⟨hmd, rfl, hr⟩
    ileft; ipureintro; exact List.cons_ne_nil x xs

/-- **What a born WAL's crash leaves**, at the kept prefix `Hc` of the history raft held: the next generation's closed
representation at the state recomputed from `Hc` (finding A: not from the store's `w`), and `Hc` at least the mark `m`
the store lent the history at, and `walHRest` (the files' `walFilesH` at `Hc = []`, area D). -/
def walBornC (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) (Hc : WalHist) : IProp GF :=
  iprop(walRepCD { h.toWalA with W := W' } (fun Hs => iprop(⌜Hs = Hc⌝)) (walAbsOfHist md Hc Hc.length) ∗
    ⌜m ≤ Hc.length⌝ ∗
    walHRest { h.toWalA with W := W' } Hc)

/-- **The crash of a born WAL whose history is lent** (decision (c)): from `walRep_crash`'s lent residue, the callback
`rnDurK_crash.law` takes (at `Φ Hc _ := walBornC h W' md m Hc`, any mask): raft lends back its history `Hs` and synced
mark `n`; the crash keeps a prefix `j` at least both marks (the store's `m`, raft's `n`: `walHistH_crashK` at
`max n m`), and from the prefix's read facts, which raft supplies, the next generation's `walRepC`. -/
theorem walRepR_born_crash (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) (E : CoPset) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walLentAt h md m ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ∗
      (⌜0 < m⌝ ∨ walPreOk h.toWalA) ⊢
      ∀ (Hs : WalHist) (n : Nat), ⌜n = 0 → snapLone Hs⌝ -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ={E}=∗
          walHistH h Hs true ∗
          ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
            ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
                walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)⌝ -∗
              walBornC h W' md m (Hs.take j) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨Hcs, Hl, Hu, Hc, Hold⟩ %Hs %n %hsn HH #Hn
  unfold walLentAt
  icases Hl with ⟨#Hm, %hl⟩
  obtain ⟨hmd, id, cid, hid⟩ := hl
  icases walHistH_preH_crash h W' Hs $$ [Hcs HH] with ⟨Hcs, HH, %H1, #Hp1, Hor⟩
  · iframe Hcs HH
  ihave %hH1 : ⌜0 < m ∨ (snapLone Hs → snapLone H1)⌝ $$ [Hor Hold]
  · icases Hold with (%hm0 | #Hold)
    · ipureintro; exact Or.inl hm0
    icases Hor with (%h1 | #Ho)
    · ipureintro; exact Or.inr h1
    · icases Ho with ⟨#Ho, #Hst⟩
      icases walPreOk_old h.toWalA H1 $$ Hold Hst Ho with %h2
      ipureintro; exact Or.inr (fun _ => h2)
  ihave #Hk : (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (max n m)) $$ []
  · rcases Nat.le_total n m with hnm | hmn
    · rw [Nat.max_eq_right hnm]; iexact Hm
    · rw [Nat.max_eq_left hmn]; iexact Hn
  icases walHistH_crashK h W' Hs (max n m) id cid (hmd.trans hid) $$ [Hcs HH Hk] with ⟨HH, %j, %hj, Hf⟩
  · iframe Hcs HH Hk
  imodintro
  iframe HH
  iexists j
  isplitr
  · ipureintro; exact ⟨by omega, hj.2⟩
  iintro %σ %hpre
  ihave Hf := Hf $$ %σ %hpre
  unfold walBornC
  ihave Hh : walFilesH { h.toWalA with W := W' } $$ [Hu Hc]
  · unfold walFilesH
    isplitl [Hu]
    · iexact Hu
    · iexact Hc
  ihave Hpl : ⌜Hs.take j ≠ []⌝ ∨ walPreLone { h.toWalA with W := W' } $$ []
  · by_cases hj0 : Hs.take j = []
    · have hs : snapLone Hs := by
        rcases List.take_eq_nil_iff.1 hj0 with h0 | h0
        · exact hsn (by omega)
        · rw [h0]; exact snapLone_nil
      have hH1' : snapLone H1 := by
        rcases hH1 with hm0 | hH1
        · exfalso
          rcases List.take_eq_nil_iff.1 hj0 with h0 | h0
          · omega
          · subst h0; simp at hj; omega
        · exact hH1 hs
      iright
      iunfold walPreLone
      iexists H1
      iframe Hp1
      ipureintro; exact hH1'
    · ileft; ipureintro; exact hj0
  icases walRepCD_ofK { h.toWalA with W := W' } (fun Hs' => iprop(⌜Hs' = Hs.take j⌝)) md id cid 0 σ (Hs.take j)
      (Hs.take j).length rfl hid $$ [Hf Hh Hpl]
    with ⟨Hr, Hx⟩
  · iframe Hf Hh Hpl
    ipureintro; rfl
  iframe Hr Hx
  ipureintro
  simp only [List.length_take]
  omega

/-- **Non-vacuity of `walRepR_born_crash`**: its callback is the one `rnDurK_crash.law` takes, so raft's crash law
gives the next generation's WAL (`walBornC`) at the kept prefix `Hc` it reads `σ` from, or `rnTakenK`. The premises
are the run's: raft's durability invariant and its crash tokens (`srvDurKeep`), and `walRep_crash`'s lent residue
(the crash view from `memberWal_crash`). -/
theorem walRepR_born_rnDurK (hR : rnDurK_crash.law (GF := GF)) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) (E : CoPset)
    (hE1 : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    letI := srvStor (GF := GF) γn
    (⊢ rnDurInvK γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗ token νk.tk -∗
      nodeCrashTok γn.cl id νk.x -∗
      (letI := h.ext; letI := h.semOk; letI := h.has
        iprop(WalFs.walCrashWal h.W W' ∗ walLentAt h md m ∗ WalFs.walUnlockedTok (W := W') ∗
          Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ∗
          (⌜0 < m⌝ ∨ walPreOk h.toWalA))) ={E}=∗
      (∃ (Hc : WalHist) (σ : StorContents), walBornC h W' md m Hc ∗ ⌜walRead Hc = some σ⌝) ∨ rnTakenK νk) := by
  iintro Hinv Hcl Hlc Hcr Htk Hnct Hw
  ihave Hcb := walRepR_born_crash h W' md m (E \ ↑rnDurKN) $$ Hw
  imod hR γn id νk h E (fun Hc _ => walBornC h W' md m Hc) hE1 hE2 $$ Hinv Hcl Hlc Hcr Htk Hnct Hcb with
    (⟨%S, %σ, %l, %Hc, HΦ, -, -, %hp, -, -, -, -⟩ | Ht)
  · imodintro
    ileft
    iexists Hc, σ
    iframe HΦ
    ipureintro; exact hp.2.2.2.2
  · imodintro
    iright
    iexact Ht

/-- (#92 n4b) **A history a closed WAL's crash keeps**: a prefix of the closed history (the drop record's, once
written) at least the synced mark `|Hs|`. At `dr = false` it is `Hs` (`walClosedKept_false`). -/
def walClosedKept (Hs : WalHist) (dr : Bool) (Hc : WalHist) : Prop :=
  ∃ j, Hs.length ≤ j ∧ Hc = (if dr then walRestartHist Hs else Hs).take j

theorem walClosedKept_false {Hs Hc : WalHist} (h : walClosedKept Hs false Hc) : Hc = Hs := by
  obtain ⟨j, hj, rfl⟩ := h
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact List.take_of_length_le hj

/-- (#92 n4b) **`walClosed_crash_core` with the kept history named**: the crash's `walRepCD` tagged with the kept prefix
(`walClosedKept`). The core of `walRepR_closed_crash`: the closed rows' pieces (its
durable state at the pinned incarnation, named, synced to `|Hs|`, with its facts) and the crash view at the new names
`W'` with the lock token and the WAL directory's call permission's half give `walRepC` at a `walAbsCrash` successor
(`walFilesK_crash` at the mark `|Hs|`, the kept prefix's facts from `walOkFrom`). -/
theorem walClosed_crash_coreD (a : WalA GF) (W' : WalFs.WalGS GF) (iw : Nat) (Hs : WalHist) (dr : Bool)
    (ic : w64 × w64) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) (d : WalDur)
    (σ : StorContents)
    (hf : walFilesFactsC ic.1 ic.2 σ (if dr then walRestartHist Hs else Hs) d ∧ d.cut = 0 ∧ d.pur = 0 ∧
          md = walMetaEnc ic.1 ic.2 ∧ m = Hs.length ∧
          c :: H = walReadsOf (if dr then walRestartHist Hs else Hs)) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir iw d ∗ WalFs.walNamed (W := a.W) a.dir iw ∗
      WalFs.walSyncedLb (W := a.W) a.dir iw Hs.length ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ⊢
      ∃ w', ⌜walAbsCrash (.made md (c :: H) m) w'⌝ ∗
        walRepCD { a with W := W' } (fun Hc => iprop(⌜walClosedKept Hs dr Hc⌝)) w' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd, #Hn, #Hsy, Hu, Hc⟩
  obtain ⟨hfc, -, hpur, hmd, hm, hab⟩ := hf
  have hok : walOkFrom Hs.length (if dr then walRestartHist Hs else Hs) := by
    cases dr
    · have hfc' : walFilesFactsC ic.1 ic.2 σ Hs d := hfc
      show walOkFrom Hs.length Hs
      intro j h1 h2
      have hj : j = Hs.length := by omega
      subst hj
      rw [List.take_of_length_le (Nat.le_refl _)]
      exact ⟨by rw [hfc'.2.1]; rfl, hfc'.2.2.1, hfc'.2.2.2.1, hfc'.2.2.2.2.1⟩
    · have hfc' : walFilesFactsC ic.1 ic.2 σ (walRestartHist Hs) d := hfc
      show walOkFrom Hs.length (walRestartHist Hs)
      exact walOkFrom_restartHist (by rw [hfc'.2.1]; rfl) hfc'.2.2.1 hfc'.2.2.2.1 hfc'.2.2.2.2.1
  have hHs : Hs ≠ [] := by
    rintro rfl
    have e0 : walRestartHist ([] : WalHist) = [] := by simp [walRestartHist, walNeedsDrop, walNeedsDropFrom]
    cases dr <;> simp [e0, walReadsOf] at hab
  generalize hgd : (if dr then walRestartHist Hs else Hs) = Hd at hfc hok hab
  have hdl : (walSrvHist d.H).length = d.H.length := by simp [walSrvHist]
  icases walFilesK_crash a W' iw d Hs.length ic.1 ic.2 hfc.2.2.2.2.2.1 hfc.2.2.2.2.2.2.1
    hfc.2.2.2.2.2.2.2 hpur $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hf⟩
  · iframe Hcs Hd Hsy Hn
  rw [← hfc.1] at hok hab
  obtain ⟨hrs, hkk⟩ := hok j hj.1 (by rw [hdl]; exact hj.2)
  obtain ⟨σ', hσ'⟩ := Option.isSome_iff_exists.mp hrs
  have hpre := And.intro hσ' hkk
  ihave Hf := Hf $$ %σ' %hpre
  have hlenj : j = ((walSrvHist d.H).take j).length := by
    rw [List.length_take, hdl]; omega
  iexists walAbsOfHist md ((walSrvHist d.H).take j) j
  isplitr
  · ipureintro
    rw [hab]
    exact walAbsOfHist_crash md (by omega) (by rw [hdl]; exact hj.2)
  ihave Hh : walFilesH { a with W := W' } $$ [Hu Hc]
  · unfold walFilesH
    isplitl [Hu]
    · iexact Hu
    · iexact Hc
  have hne : (walSrvHist d.H).take j ≠ [] := by
    intro h0
    rcases List.take_eq_nil_iff.1 h0 with h0 | h0
    · have : Hs.length ≠ 0 := fun h0 => hHs (List.eq_nil_of_length_eq_zero h0)
      omega
    · rw [h0] at hab; simp [walReadsOf] at hab
  icases walRepCD_ofK { a with W := W' } (fun Hc => iprop(⌜walClosedKept Hs dr Hc⌝)) md ic.1 ic.2 0 σ'
      ((walSrvHist d.H).take j) j hlenj hmd $$ [Hf Hh]
    with ⟨Hr, -⟩
  · iframe Hf Hh
    isplitr
    · ileft; ipureintro; exact hne
    ipureintro
    exact ⟨j, hj.1, by rw [hgd, hfc.1]⟩
  iexact Hr

/-- **The closed arm's crash, given the crash view** (the core of `walRepR_closed_crash`; `walClosed_crash_coreD` less
the tag). -/
theorem walClosed_crash_core (a : WalA GF) (W' : WalFs.WalGS GF) (iw : Nat) (Hs : WalHist) (dr : Bool)
    (ic : w64 × w64) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat) (d : WalDur)
    (σ : StorContents)
    (hf : walFilesFactsC ic.1 ic.2 σ (if dr then walRestartHist Hs else Hs) d ∧ d.cut = 0 ∧ d.pur = 0 ∧
          md = walMetaEnc ic.1 ic.2 ∧ m = Hs.length ∧
          c :: H = walReadsOf (if dr then walRestartHist Hs else Hs)) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir iw d ∗ WalFs.walNamed (W := a.W) a.dir iw ∗
      WalFs.walSyncedLb (W := a.W) a.dir iw Hs.length ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ⊢
      ∃ w', ⌜walAbsCrash (.made md (c :: H) m) w'⌝ ∗ walRepC { a with W := W' } w' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro H0
  icases walClosed_crash_coreD a W' iw Hs dr ic md c H m d σ hf $$ H0 with ⟨%w', %hw, Hr⟩
  iexists w'
  isplitr; · ipureintro; exact hw
  iapply walRepCD_C $$ Hr

/-- **The closed arm's crash, given the crash view** (the closed arm's area crash token is dropped: the caller made
the view with another; `walRepR_closed_crashA` makes it with this one). -/
theorem walRepR_closed_crash (a : WalA GF) (W' : WalFs.WalGS GF) (iw : Nat) (Hs : WalHist) (dr : Bool)
    (ic : w64 × w64) (w : WalAbs) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ walClosedK a iw Hs dr ic w ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ⊢
      ∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC { a with W := W' } w' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro ⟨-, H, -⟩; iexfalso; iexact H
  · simp only [walClosedK]; iintro ⟨-, H, -⟩; iexfalso; iexact H
  simp only [walClosedK]
  iintro ⟨Hcs, ⟨%d, %σ, Hd, #Hn, #Hsy, -, %hf⟩, Hu, Hc⟩
  iapply walClosed_crash_core a W' iw Hs dr ic md c H m d σ hf
  iframe Hcs Hd Hn Hsy Hu Hc

/-- **(Ruling (A), 2026-12-09) The closed arm's crash, making its own crash view**: the area's persistent invariants
`walAreaInv a` (beside the store), the old generation's `crashed`, the closed arm (with the area's crash token) and the
crash rest (premise `Q` giving W1, the files `D` taken before, none under the area) give, at a new generation `W'` of
the WAL's names (`walInv_crash`): its roots and facts, `walStart` at `L'`, `walPast`, the new crash token, the boot
files, the area root's durability at `W'` (the old copy across the crash, Q3), the crash rest with the area's files taken, and, given the WAL directory's call permission's half at the new
generation, `walRepC` at a `walAbsCrash` successor. The rest of `walInv_crash`'s post is what `walBootCrash` takes
(as `memberWal_crashBoot`). No crash view is a premise. -/
theorem walRepR_closed_crashA (L' : GooseLocalGS GF) (a : WalA GF) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now a.jr i) (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E)
    (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs) :
    letI := a.ext; letI := a.semOk; letI := a.has
    (⊢ walAreaInv a -∗ crashed (hC := hG.goose_localGS.goose_crashGS) -∗ walClosedK a iw Hs dr ic w -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := L')) D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (s' : AbsDiskState) (D' : List Fs.Ino),
        ⌜W'.roots = a.R ∧ s'.area = a.r ∧ WalFs.DirsAvoid a.R a.jr s' ∧ WalFs.WalsBounded s' ∧
          WalFs.DirsRoots a.R s' ∧ Fs.TreeWf a.R V'.now ∧
          (∀ nm J, walNameOk nm → V'.now.entry a.jr nm = some (.dir J) → WalFs.NoDirX (Fs.entsOf V'.now J)) ∧
          (∀ nm J, walNameOk nm → V'.now.entry a.jr nm = some (.dir J) → ∀ b ∈ WalFs.walTmps, ∀ J',
            Fs.entsOf V'.now J !! b ≠ some (.dir J')) ∧
          ∀ i ∈ D', WalFs.InAreaDir V'.now a.jr i⌝ ∗
        WalFs.walStart L' W' walCodec walSrvMr a.R a.jr a.r s' V'.now ∗
        WalFs.walPast (W := W') s' ∗ WalFs.walCrashTok (W := W') ∗ WalFs.dirDurable (W := W') a.r ∗
        ([∗list] i ∈ WalFs.bootFiles V'.now a.jr, trFile (hG := ⟨hG.goose_globalGS, L'⟩) i False) ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := L')) (D' ++ D) false V' ∗
        (Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.dir) (1 : Qp).half -∗
          ∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC { a with W := W' } w')) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro #Hai #Hcrd Hk Hrest
  iunfold walAreaInv at Hai
  icases Hai with ⟨#Hinv, #Hsh, #Hdd⟩
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iexfalso; iexact Hk
  · simp only [walClosedK]; iexfalso; iexact Hk
  simp only [walClosedK]
  icases Hk with ⟨%d, %σ, Hd, #Hn, #Hsy, Ht, %hf⟩
  imod WalFs.walInv_crash walCodec walCodec_ok walSrvMr Q hQ ⟨hG.goose_globalGS.gooseAllG⟩ hG.goose_localGS L'
    a.W a.R a.jr a.r V' D hD E hE hE' $$ Hinv Hcrd Ht Hsh Hrest
    with ⟨%W', %s', %D', Hcw, %hp, Hst, Hpa, Hu, Hct', Hbf, Hrest⟩
  icases WalFs.dirDurable_crash_keep a.W W' a.r $$ Hcw Hdd with ⟨Hcw, #Hdd'⟩
  imodintro
  iexists W', s', D'
  iframe Hst Hpa Hct' Hdd' Hbf Hrest
  isplitr
  · ipureintro; exact hp
  iintro Hc
  iapply walClosed_crash_core a W' iw Hs dr ic md c H m d σ hf
  iframe Hcw Hd Hn Hsy Hu Hc

end crash

end Robust
end EtcdGrove
end Perennial
