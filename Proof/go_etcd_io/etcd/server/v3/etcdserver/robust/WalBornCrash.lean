/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component, decision (c) of 2026-12-09: the WAL history lent to raft; branch
`robust-scaffold-rndur/2026-12-09`, not for landing).** The crash of a born WAL (`WalAbs.made md (c :: H) m`) whose
history `walHistH` raft's durable invariant (`rnDurInvK`) owns for the whole run: the store's born arm only lends it,
and gets it back at a crash through `rnDurK_crash.law`'s callback, which returns a prefix `Hs.take j` (`n ≤ j ≤ |Hs|`,
`n` the synced mark) of the history raft held then. The next generation's abstract state is recomputed from that
prefix (`walAbsOfHist`, `WalReads.lean`), not taken from the store's ghost state.

- `walRepC_ofK`: closed files at rest (`walFilesK ∗ walFilesH`, any history `Hc`) are `walRepC` at the state recomputed
  from `Hc` (`walAbsOfHist`), whether `Hc` is empty (not born) or not.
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

/-- **Closed files at rest are the recomputed state's closed representation**: `walFilesK ∗ walFilesH` at a history
`Hc` with the metadata `md` are `walRepC` at `walAbsOfHist md Hc |Hc|` (`made md [] 0` when `Hc = []`). -/
theorem walRepC_ofK (a : WalA GF) (md : WalMeta) (id cid : w64) (i : Nat) (σ : StorContents) (Hc : WalHist)
    (n : Nat) (hn : n = Hc.length) (hmd : md = walMetaEnc id cid) :
    walFilesK a id cid i σ Hc false ∗ walFilesH a ⊢ walRepC a (walAbsOfHist md Hc n) := by
  subst hn
  rcases Hc with _ | ⟨x, xs⟩
  · have e : walAbsOfHist md ([] : WalHist) ([] : WalHist).length = .made md [] 0 := by
      simp [walAbsOfHist, walReadsOf]
    rw [e]
    unfold walRepC
    dsimp only
    iintro H
    isplitr
    · ipureintro; rfl
    iright
    iexists σ, id, cid
    isplitl [H]
    · iapply walFilesK_C a id cid i σ [] $$ H
    · ipureintro; exact hmd
  · obtain ⟨c, H, he⟩ := walAbsOfHist_cons md (x :: xs).length (List.cons_ne_nil x xs)
    have hr : c :: H = walReadsOf (x :: xs) := by
      simp only [walAbsOfHist] at he
      injection he with _ h2 _
      exact h2.symm
    rw [he]
    unfold walRepC
    dsimp only
    iintro ⟨HK, Hh⟩
    iexists i, σ, id, cid, (x :: xs)
    iframe HK Hh
    ipureintro
    exact ⟨hmd, rfl, hr⟩

/-- **What a born WAL's crash leaves**, at the kept prefix `Hc` of the history raft held: the next generation's closed
representation at the state recomputed from `Hc` (finding A: not from the store's `w`), and `Hc` at least the mark `m`
the store lent the history at. -/
def walBornC (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) (Hc : WalHist) : IProp GF :=
  iprop(walRepC { h.toWalA with W := W' } (walAbsOfHist md Hc Hc.length) ∗ ⌜m ≤ Hc.length⌝)

/-- **The crash of a born WAL whose history is lent** (decision (c)): from `walRep_crash`'s lent residue, the callback
`rnDurK_crash.law` takes (at `Φ Hc _ := walBornC h W' md m Hc`, any mask): raft lends back its history `Hs` and synced
mark `n`; the crash keeps a prefix `j` at least both marks (the store's `m`, raft's `n`: `walHistH_crashK` at
`max n m`), and from the prefix's read facts, which raft supplies, the next generation's `walRepC`. -/
theorem walRepR_born_crash (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) (E : CoPset) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walLentAt h md m ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      ∀ (Hs : WalHist) (n : Nat),
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ={E}=∗
          walHistH h Hs true ∗
          ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
            ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
                walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)⌝ -∗
              walBornC h W' md m (Hs.take j) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨Hcs, Hl, Hu, Hc⟩ %Hs %n HH #Hn
  unfold walLentAt
  icases Hl with ⟨#Hm, %hl⟩
  obtain ⟨hmd, id, cid, hid⟩ := hl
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
  isplitl [Hf Hu Hc]
  · iapply walRepC_ofK { h.toWalA with W := W' } md id cid 0 σ (Hs.take j) (Hs.take j).length rfl hid
    iframe Hf
    unfold walFilesH
    isplitl [Hu]
    · iexact Hu
    · iexact Hc
  · ipureintro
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
          Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half)) ={E}=∗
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

/-- **The crash of the restart store's closed arm** (the closed rows `walClosedK`: before the handle is chosen), from
the crash view and the next generation's lock token and call permission's half: the files are synced to the read
history `Hs` (`walSyncedLb … |Hs|`), so the crash keeps the read history or, after the drop record, it or the dropped
one; either reads (`walOkFrom`), and the next generation is `walRepC` at a `walAbsCrash` successor. No `walInv`
here: the crash view is the caller's (`walInv_crash` at the area's invariant). -/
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
  iintro ⟨Hcs, ⟨%d, %σ, Hd, #Hn, #Hsy, %hf⟩, Hu, Hc⟩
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
  generalize (if dr then walRestartHist Hs else Hs) = Hd at hfc hok hab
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
  iapply walRepC_ofK { a with W := W' } md ic.1 ic.2 0 σ' ((walSrvHist d.H).take j) j hlenj hmd
  iframe Hf
  unfold walFilesH
  isplitl [Hu]
  · iexact Hu
  · iexact Hc

end crash

end Robust
end EtcdGrove
end Perennial
