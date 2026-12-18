/- Lean-first (no Rocq counterpart).

# The first start's `db` removal and `blank` flip in the keep slot (hNS H7, F3; 2026-12-08)

`bootstrap`'s step 7 (`removeBackendDurably`, N3) and the flip of the slot row's `blank` to `false` after it (F3,
`notes/n3/h7-composition-plan.md` §3 item 7). The row's `db` state is reset at N3's unlink commit
(`srvKeepFirst_dbRemoved`) and `blank` flipped at its `Fsync` (`srvKeepFirst_blankOff`); both find the row's data
claims by agreement with code's halves (`dataRow_agree`), so the row's text is unchanged.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Spec.os.RemoveN

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section agree
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable {E : CoPset}

-- TODO (hNS H7, F3): `osNames_overlap` belongs beside `NamesCoh` in `GooseLang/Ext/Fs` (`TreeSharedClaims.lean`); it
-- is here to keep the edit out of every module's cone.
/-- (hNS H7, F3, 2026-12-08) **Two claims on a directory sharing a name are the same claim**: the claims' name sets
are disjoint unless equal (`NamesCoh.disj`), so two fractions holding a common name `b` are at one key and agree. -/
theorem osNames_overlap (R : Roots) (j : Ino) (N N' : NameSet) (dq dq' : DFrac) (h h' : NamesH) (b : GoString)
    (hb : N.Mem b) (hb' : N'.Mem b) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (GF := GF) R -∗ osNames j N dq h -∗ osNames j N' dq' h' ={E}=∗
      ⌜N = N' ∧ h = h'⌝ ∗ osNames j N dq h ∗ osNames j N' dq' h' := by
  have hN : N ≠ .only [] := by rintro rfl; simp [NameSet.Mem] at hb
  have hN' : N' ≠ .only [] := by rintro rfl; simp [NameSet.Mem] at hb'
  unfold osSharedInv
  iintro #Hsi H H'
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  rw [osNames_of_ne _ _ hN, osNames_of_ne _ _ hN']
  ihave %hl := gAuth_lookup _ _ _ _ _ _ $$ HAn H
  ihave %hl' := gAuth_lookup _ _ _ _ _ _ $$ HAn H'
  have hNN : N = N' := Classical.byContradiction fun hne => hcoh.2.disj _ _ _ _ _ _ hl hl' hne hb hb'
  subst hNN
  have hhh : h = h' := by rw [hl] at hl'; exact Option.some.inj hl'
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists Vs, Γn; iframe; ipureintro; exact hcoh
  imodintro
  iframe H H'
  ipureintro; exact ⟨rfl, hhh⟩

/-- (hNS H7, F3) A whole directory's claims are its one claim (`DirCl.own_whole` without `SrvKeep`'s section
instances). -/
theorem DirCl.own_whole' (j : Ino) (q : Qp) (h : NamesH) :
    DirCl.own (GF := GF) j q (.whole h) ⊣⊢ osNames j (.except []) (DFrac.own q) h := by
  unfold DirCl.own DirCl.claims
  exact BigSepL.bigSepL_singleton

/-- (hNS H7, F3) A split directory's claims are its two claims. -/
theorem DirCl.own_split (j : Ino) (q : Qp) (x : GoString) (h1 h2 : NamesH) :
    DirCl.own (GF := GF) j q (.split x h1 h2) ⊣⊢
      osNames j (.only [x]) (DFrac.own q) h1 ∗ osNames j (.except [x]) (DFrac.own q) h2 := by
  unfold DirCl.own DirCl.claims
  exact BigSepL.bigSepL_cons.trans (sep_congr .rfl BigSepL.bigSepL_singleton)

/-- (hNS H7, F3) **A directory's claims at a name**: the claim holding `b`, whose history gives `c.val` at `b`, and
the rest. -/
theorem DirCl.own_at (j : Ino) (q : Qp) (c : DirCl) (b : GoString) :
    DirCl.own (GF := GF) j q c ⊢ ∃ (N : NameSet) (hh : NamesH), ⌜N.Mem b ∧ ∀ K, c.val j K b = hh.valAfter j K b⌝ ∗
      osNames j N (DFrac.own q) hh ∗ (osNames j N (DFrac.own q) hh -∗ DirCl.own j q c) := by
  cases c with
  | whole h =>
    iintro H
    icases (DirCl.own_whole' j q h).1 $$ H with H
    iexists .except [], h
    iframe H
    isplitr
    · ipureintro; exact ⟨by simp [NameSet.Mem], fun K => rfl⟩
    iintro H; iapply (DirCl.own_whole' j q h).2; iexact H
  | split x h1 h2 =>
    iintro H
    icases (DirCl.own_split j q x h1 h2).1 $$ H with ⟨H1, H2⟩
    by_cases hx : b = x
    · iexists .only [x], h1
      iframe H1
      isplitr
      · ipureintro; exact ⟨by simp [NameSet.Mem, hx], fun K => by simp [DirCl.val, hx]⟩
      iintro H1; iapply (DirCl.own_split j q x h1 h2).2; iframe H1 H2
    · iexists .except [x], h2
      iframe H2
      isplitr
      · ipureintro; exact ⟨by simp [NameSet.Mem, hx], fun K => by simp [DirCl.val, hx]⟩
      iintro H2; iapply (DirCl.own_split j q x h1 h2).2; iframe H1 H2

/-- (hNS H7, F3) **Two holders of a directory's claims agree on each name's value** in every crash view. -/
theorem DirCl.val_agree (R : Roots) (j : Ino) (c c' : DirCl) (q q' : Qp) (b : GoString) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (GF := GF) R -∗ DirCl.own j q c -∗ DirCl.own j q' c' ={E}=∗
      ⌜∀ K, c.val j K b = c'.val j K b⌝ ∗ DirCl.own j q c ∗ DirCl.own j q' c' := by
  iintro #Hsi H H'
  icases DirCl.own_at j q c b $$ H with ⟨%N, %hh, ⟨%hb, %hv⟩, H, Hc⟩
  icases DirCl.own_at j q' c' b $$ H' with ⟨%N', %hh', ⟨%hb', %hv'⟩, H', Hc'⟩
  imod osNames_overlap R j N N' _ _ hh hh' b hb hb' hE $$ Hsi H H' with ⟨⟨%-, %he⟩, H, H'⟩
  subst he
  imodintro
  isplitr
  · ipureintro; intro K; rw [hv K, hv' K]
  isplitl [H Hc]
  · iapply Hc; iexact H
  · iapply Hc'; iexact H'

/-- (hNS H7, F3) **The slot row's data claims are code's**: the row's data directory `jd` (code's), its claims
`cd` with half of them, and `DataSub`'s halves, against code's halves of the data and member directories' claims
`cdc` and `cmc` (naming `member` and `snap` as `jm` and `js` in the view keeping every entry) and of the snapshot
directory's `hsc`: the row's `DataSub` is code's member and snapshot directories, the snapshot directory's
history code's. Everything is given back. -/
theorem dataRow_agree (R : Roots) (jd jm js : Ino) (cd cdc cmc : DirCl) (hsc : NamesH) (ms : DataSub) (n : Nat)
    (blank : Bool) (hE : ↑osShN ⊆ E) (hH : dataLeftH jd cd ms n blank)
    (hjm : cdc.val jd (fun _ => True) go!"member" = some (.dir jm))
    (hjs : cmc.val jm (fun _ => True) go!"snap" = some (.dir js)) :
    ⊢ osSharedInv (GF := GF) R -∗ DirCl.own jd (1 : Qp).half cd -∗ dataSubClaims (1 : Qp).half ms -∗
      DirCl.own jd (1 : Qp).half cdc -∗ DirCl.own jm (1 : Qp).half cmc -∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ={E}=∗
      ⌜∃ cm, ms = some (jm, cm, some (js, hsc))⌝ ∗ DirCl.own jd (1 : Qp).half cd ∗ dataSubClaims (1 : Qp).half ms ∗
      DirCl.own jd (1 : Qp).half cdc ∗ DirCl.own jm (1 : Qp).half cmc ∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hsc := by
  iintro #Hsi Hcd Hms Hcdc Hcmc Hs
  have hP := hH (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  imod DirCl.val_agree R jd cd cdc _ _ go!"member" hE $$ Hsi Hcd Hcdc with ⟨%hvd, Hcd, Hcdc⟩
  have hm : cd.val jd (fun _ => True) go!"member" = some (.dir jm) := by rw [hvd]; exact hjm
  obtain ⟨-, -, hP⟩ := hP
  rcases hP with ⟨hn, -⟩ | ⟨jm', cm, ss, hms, hjm', -, -, hP⟩
  · rw [hm] at hn; cases hn
  rw [hm] at hjm'
  cases hjm'
  subst hms
  rcases ss with _ | ⟨js', hs'⟩
  · -- no snapshot claim in the row: its view has no `snap`, against code's
    rcases hP with ⟨hn, -⟩ | ⟨js'', hs'', hss, -⟩
    · simp only [dataSubClaims]
      imod DirCl.val_agree R jm cm cmc _ _ go!"snap" hE $$ Hsi Hms Hcmc with ⟨%hvm, -, -⟩
      rw [hvm, hjs] at hn; cases hn
    · cases hss
  rcases hP with ⟨hn, -⟩ | ⟨js'', hs'', hss, hjs', -⟩
  · simp only [dataSubClaims]
    icases Hms with ⟨Hcm, -⟩
    imod DirCl.val_agree R jm cm cmc _ _ go!"snap" hE $$ Hsi Hcm Hcmc with ⟨%hvm, -, -⟩
    rw [hvm, hjs] at hn; cases hn
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  simp only [dataSubClaims]
  icases Hms with ⟨Hcm, Hs'⟩
  imod DirCl.val_agree R jm cm cmc _ _ go!"snap" hE $$ Hsi Hcm Hcmc with ⟨%hvm, Hcm, Hcmc⟩
  rw [hvm, hjs] at hjs'
  cases hjs'
  ihave %he := osNames_agree js (.except []) _ _ hs' hsc $$ Hs' Hs
  subst he
  imodintro
  iframe Hcd Hcdc Hcmc Hcm Hs' Hs
  ipureintro; exact ⟨cm, rfl⟩

end agree

/-! ## The unlink of `db` in the row's claim: pure facts -/

section pure
variable [GooseExts]

/-- `valAfter` of a claim with an entry logged that the crash drops or that does not write the name: as before. -/
theorem NamesH.valAfter_log_skip' (h : NamesH) (x : Nat) (e : Fs.LogEntry) (c : Ents) (j : Ino) (K : Nat → Prop)
    (b : GoString) (hn : ¬ (K x ∧ e.op.Writes j b)) : (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp [List.filter_append, hn]

/-- `valAfter` of a claim with an entry logged that the crash keeps and that writes the name: the entry's. -/
theorem NamesH.valAfter_log_last' (h : NamesH) (x : Nat) (e : Fs.LogEntry) (c : Ents) (j : Ino) (K : Nat → Prop)
    (b : GoString) (hK : K x) (hw : e.op.Writes j b) : (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp [List.filter_append, hK, hw]

/-- The row's claim on `js` after the unlink's outcome `o` (`rmFileOutN`'s `claimOut`, at the names `.except []`). -/
def rmOutH (js : Ino) (i : Ino) (hs : NamesH) : Option (Nat × Nat) → NamesH
  | none => hs
  | some (x, s) => hs.log x (rmFileEnt js go!"db" i s) (restrictN (.except []) (GMap.delete go!"db" hs.cur))

/-- After the unlink, each name of `js` holds what it held, or `db` nothing. -/
theorem rmOutH_valAfter (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) (K : Nat → Prop) (b : GoString) :
    (rmOutH js i hs o).valAfter js K b = hs.valAfter js K b ∨
      (b = go!"db" ∧ (rmOutH js i hs o).valAfter js K b = none) := by
  rcases o with _ | ⟨x, s⟩
  · left; rfl
  simp only [rmOutH]
  by_cases hw : (rmFileEnt js go!"db" i s).op.Writes js b
  · have hb : b = go!"db" := by
      rcases hw with hw | ⟨j0, b0, hw⟩
      · simp [rmFileEnt, MetaOp.slots] at hw; exact hw
      · simp [rmFileEnt] at hw
    subst hb
    by_cases hK : K x
    · right; refine ⟨rfl, ?_⟩
      rw [NamesH.valAfter_log_last' _ _ _ _ _ _ _ hK hw, restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
      exact GMap.lookup_delete_eq _ _
    · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hK h.1)
  · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hw h.2)

/-- The unlink's entries are the claim's, and one more. -/
theorem rmOutH_ents (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) :
    ∀ xe ∈ hs.ents, xe ∈ (rmOutH js i hs o).ents := by
  intro xe hxe
  rcases o with _ | ⟨x, s⟩
  · exact hxe
  · simp [rmOutH, NamesH.log, hxe]

/-- The unlink's new entries write `db` only as an unlink. -/
theorem rmOutH_ents_new (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) :
    ∀ xe ∈ (rmOutH js i hs o).ents, xe ∈ hs.ents ∨ xe.2.1.op = .remove js go!"db" (.file i) := by
  intro xe hxe
  rcases o with _ | ⟨x, s⟩
  · exact .inl hxe
  simp only [rmOutH, NamesH.log, List.mem_append, List.mem_singleton] at hxe
  rcases hxe with hxe | rfl
  · exact .inl hxe
  · exact .inr rfl

/-- (hNS H7, N3 rev. 5; rev. 6) **The unlink keeps `dbDurOk`**: an unlink above `n` is the second disjunct's. -/
theorem dbDurOk_rmOut (js i : Ino) (hs : NamesH) (n : Nat) (o : Option (Nat × Nat))
    (hok : dbDurOk js hs n) : dbDurOk js (rmOutH js i hs o) n := by
  right
  intro xe hxe _ hn
  rcases rmOutH_ents_new js i hs o xe hxe with hold | hop
  · rcases hok with hb | hu
    · exact absurd (hb xe hold ‹_›) (by omega)
    · exact hu xe hold ‹_› hn
  · exact ⟨i, hop⟩

/-- **The unlink keeps the state's tie**: a crash keeping the unlink finds no `db`; one dropping it, the old. -/
theorem dbTie_rmOut (js i : Ino) (hs : NamesH) (n : Nat) (o : Option (Nat × Nat)) (st : CState)
    (ht : dbTie js hs n st) : dbTie js (rmOutH js i hs o) n st := by
  intro K hK i' hv
  have hK' : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y :=
    fun y e E hm hy => hK y e E (rmOutH_ents js i hs o _ hm) hy
  rcases rmOutH_valAfter js i hs o K go!"db" with he | ⟨-, he⟩
  · rw [he] at hv; exact ht K hK' i' hv
  · rw [he] at hv; cases hv

/-- **The unlink keeps the data directory's shape** (`dataLeftH`): `db` is the only name it moves, and to nothing,
which `dataLeftP` admits. -/
theorem dataLeftH_rmOut (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js i : Ino) (hs : NamesH) (n : Nat)
    (blank : Bool) (o : Option (Nat × Nat)) (hH : dataLeftH jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftH jd cd (some (jm, cm, some (js, rmOutH js i hs o))) n blank := by
  intro K hK
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (rmOutH js i hs o) (by simp [dataHs]) y e E (rmOutH_ents js i hs o _ hm) hy
  obtain ⟨h1, h2, h3⟩ := hH K hK'
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm', cm', ss, hms, hjm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  refine .inr ⟨jm, cm, _, rfl, hjm, h4, h5, ?_⟩
  rcases h6 with h6 | ⟨js', hs', hss, hjs, h7, h8, h9, h10⟩
  · exact .inl h6
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  have hv := rmOutH_valAfter js i hs o K
  refine .inr ⟨js, _, rfl, hjs, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases hv b with he | ⟨rfl, -⟩
    · rw [he] at hb; exact h7 b hb
    · simp
  · have ht : (rmOutH js i hs o).valAfter js K go!".touch" = hs.valAfter js K go!".touch" := by
      rcases hv go!".touch" with he | ⟨hb, -⟩
      · exact he
      · exact absurd hb (by decide)
    unfold touchP at h8 ⊢; rw [ht]; exact h8
  · rcases hv go!"db" with he | ⟨-, he⟩
    · rw [he]; exact h9
    · exact .inl he
  · intro b J' hb
    rcases hv b with he | ⟨-, he⟩
    · rw [he]; exact h10 b J' hb
    · rw [he]; simp

/-- (F3) **`blank := false` and a larger bound keep the data directory's shape**: `blank = false` admits more
(`dataLeftP`'s absent arms), and a crash keeping the entries below a larger bound keeps those below `n`. -/
theorem dataLeftH_blankOff (jd : Ino) (cd : DirCl) (ms : DataSub) (n n' : Nat) (blank : Bool) (hn : n ≤ n')
    (hH : dataLeftH jd cd ms n blank) : dataLeftH jd cd ms n' false := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := hH K (fun c hc y e E hm hy => hK c hc y e E hm (by omega))
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨h3, -⟩ | ⟨jm, cm, ss, hms, hjm, h4, h5, h6⟩
  · exact .inl ⟨h3, rfl⟩
  refine .inr ⟨jm, cm, ss, hms, hjm, h4, h5, ?_⟩
  rcases h6 with ⟨h6, -⟩ | h6
  · exact .inl ⟨h6, rfl⟩
  · exact .inr h6

/-- Roots name each path once. -/
theorem roots_root_unique (R : Roots) (hR : RootsOk R) (p : GoString) (j j' : Ino) (hj : (p, j) ∈ R)
    (hj' : (p, j') ∈ R) : j = j' := by
  obtain ⟨hnd, -, -⟩ := hR
  revert hj hj' hnd
  induction R with
  | nil => intro hj; cases hj
  | cons a R ih =>
    intro hj hj' hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at hj hj'
    rcases hj with rfl | hj <;> rcases hj' with he | hj'
    · simp only [Prod.mk.injEq] at he; exact he.2.symm
    · exact absurd ⟨_, hj', rfl⟩ hnd.1
    · subst he; exact absurd ⟨_, hj, rfl⟩ hnd.1
    · exact ih hj hj' hnd.2

end pure


/-! ## The row's `db` steps -/

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The unlink's claim, as `rmOutH` names it. -/
theorem rmFileOutN_claim [go.BasicIntoValInj] (js i : Ino) (hs : NamesH) (dq : DFrac) (o : Option (Nat × Nat)) :
    rmFileOutN (GF := GF) js (.except []) go!"db" i hs dq o ⊢ osNames js (.except []) dq (rmOutH js i hs o) := by
  unfold rmFileOutN
  rcases o with _ | ⟨x, s⟩
  · iintro ⟨-, H⟩; simp only [claimOut, rmOutH]; iexact H
  · iintro ⟨-, H⟩; simp only [claimOut, rmOutH]; iexact H

/-- The unlink moves the `db` row's claim. -/
theorem dbKeepF_rmOut (js i : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) (o : Option (Nat × Nat)) :
    dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank D ⊢
      dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js (rmOutH js i hs o) n blank D := by
  unfold dbKeepF
  iintro ⟨%γk, %st, Hv, Hi, Hok, %ht, Hth⟩
  iexists γk, st
  iframe Hv Hi Hok Hth
  ipureintro; exact dbTie_rmOut js i hs n o st ht

/-- (F3) **`db` gone from every crash below `n`: the `db` row at `blank = false`**, a fresh state `none`. -/
theorem dbKeepF_blankOff (js : Ino) (hs : NamesH) (n : Nat)
    (hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) → hs.valAfter js K go!"db" = none) :
    ⊢ |==> dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n false ∅ := by
  imod ghostVar_alloc (GF := GF) (none : CState) with ⟨%γk, Hv⟩
  icases (ghostVar_split_half γk (1 : Qp) (none : CState)).1 $$ Hv with ⟨Hv1, Hv2⟩
  imodintro
  unfold dbKeepF
  iexists γk, none
  iframe Hv1
  simp only [invResS, dbStOk, thrResS, dbIdle, CsWf]
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro
    intro K hK i hv
    rw [hnone K hK] at hv; cases hv
  iframe Hv2
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  ipureintro; trivial

end steps

/-! ## The slot row's `db` steps (`.first false`, `e = false`) -/

section row
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (F3) **The WAL row at `blank := false`** (before the `e` flip): `walNoSaveF0`'s third arm. -/
theorem walNoSaveR_blankOff (h : WalH GF) (blank : Bool) (γw : GName) :
    walNoSaveR h blank false γw ⊢ walNoSaveR h false false γw := by
  unfold walNoSaveR walNoSaveF0I
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  iintro ⟨Hd, (⟨%i, %o, ⟨Hi, %hns, Hc, -⟩, Hw⟩ | ⟨-, Hl⟩)⟩
  · iframe Hd
    ileft
    iexists i, o
    iframe Hi Hc Hw
    isplitr
    · ipureintro; exact hns
    iright; iright; ipureintro; trivial
  · iframe Hd
    iright
    iframe Hl

/-- (hNS H7, F3; the lead's `dataKeepF_agree`) **The row's data claims are code's**, opened: given code's halves of
the data and member directories' claims (`member`, `snap` naming `jm`, `js` in the view keeping every entry), its
half of the snapshot directory's, and the data directory's root `jd`, the row's existentials are code's. (hNS H7,
T4 rev. 4) And the row's half of its state ghost `γdr`, at the row's state, the `db` row at its data `Dd`. -/
theorem dataKeepF_agree (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (R : Roots) (jd jm js : Ino)
    (cdc cmc : DirCl) (hsc : NamesH) {E : CoPset} (hE : ↑osShN ⊆ E) (hR : RootsOk h.R) (hjd : (dd, jd) ∈ h.R)
    (hjm : cdc.val jd (fun _ => True) go!"member" = some (.dir jm))
    (hjs : cmc.val jm (fun _ => True) go!"snap" = some (.dir js)) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      osSharedInv R -∗ dataKeepF h dd blank false γc γo γoq γk γdr -∗ DirCl.own jd (1 : Qp).half cdc -∗
      DirCl.own jm (1 : Qp).half cmc -∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ={E}=∗
      ∃ (cd cm : DirCl) (n : Nat) (Dd : bbolt.Data),
        ⌜dd ≠ h.r ∧ cleanAbsPath dd ∧ dd.length < 4096 ∧ dataLeftH jd cd (some (jm, cm, some (js, hsc))) n blank⌝ ∗
        DirCl.own jd (1 : Qp).half cd ∗ DirCl.own jm (1 : Qp).half cm ∗
        osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗ osCommitLb n ∗
        ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), Dd) ∗
        ((⌜dbDurOk js hsc n⌝ ∗ dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hsc n blank Dd ∗
          dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino)) ∨
          (⌜blank = false⌝ ∗ dbOpenF js hsc n γc γo γoq)) ∗
        DirCl.own jd (1 : Qp).half cdc ∗ DirCl.own jm (1 : Qp).half cmc ∗
        osNames js (.except []) (DFrac.own (1 : Qp).half) hsc)) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold dataKeepF
  iintro #Hsi Hrow Hcdc Hcmc Hs
  icases Hrow with ⟨%jd', %cd, %ms, %n, %Dd, ⟨%hjd', %hne, %hcl, %hlen, %hH⟩, Hcd, Hms, #Hn, Hdr, Hdb⟩
  have hj := roots_root_unique h.R hR dd jd' jd hjd' hjd
  subst hj
  rw [dataSubRow_false]
  imod dataRow_agree R jd' jm js cd cdc cmc hsc ms n blank hE hH hjm hjs $$ Hsi Hcd Hms Hcdc Hcmc Hs
    with ⟨%hms, Hcd, Hms, Hcdc, Hcmc, Hs⟩
  obtain ⟨cm, rfl⟩ := hms
  simp only [dataSubClaims, dataDbRow]
  icases Hms with ⟨Hcm, Hsr⟩
  imodintro
  iexists cd, cm, n, Dd
  iframe Hcd Hcm Hsr Hn Hdb Hcdc Hcmc Hs Hdr
  ipureintro; exact ⟨hne, hcl, hlen, hH⟩

/-- (hNS H7, F3) **Closing the row** at the claims `cd`, `cm`, `hs`. -/
theorem dataKeepF_close (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (jd jm js : Ino)
    (cd cm : DirCl) (hs : NamesH) (n : Nat) (Dd : bbolt.Data) (hjd : (dd, jd) ∈ h.R) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
    ⌜dd ≠ h.r ∧ cleanAbsPath dd ∧ dd.length < 4096 ∧ dataLeftH jd cd (some (jm, cm, some (js, hs))) n blank⌝ ∗
      DirCl.own jd (1 : Qp).half cd ∗ DirCl.own jm (1 : Qp).half cm ∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ osCommitLb n ∗
      ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) ∗
      ((⌜dbDurOk js hs n⌝ ∗ dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank Dd ∗
          dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino)) ∨
        (⌜blank = false⌝ ∗ dbOpenF js hs n γc γo γoq)) -∗
    dataKeepF h dd blank false γc γo γoq γk γdr)) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold dataKeepF
  iintro ⟨⟨%hne, %hcl, %hlen, %hH⟩, Hcd, Hcm, Hs, #Hn, Hdr, Hdb⟩
  iexists jd, cd, some (jm, cm, some (js, hs)), n, Dd
  rw [dataSubRow_false]
  simp only [dataSubClaims, dataDbRow]
  iframe Hcd Hcm Hs Hn Hdb Hdr
  ipureintro; exact ⟨hjd, hne, hcl, hlen, hH⟩

/-- (hNS H7, F3 (b), step 7) **At N3's unlink, the row's half of the snapshot directory's claim for the AU**: the
row at `blank = true` (the Discard case (B)) gives its half `hsc` (code's, by agreement), and takes back the unlink's
outcome: the claim `rmOutH`, `dbDurOk` (its second disjunct above `n`), the `db` row's tie and the data directory's
shape kept. The `db` state is not reset here (a crash dropping the unlink still finds the file): `blankOff` does it
once the unlink is committed. (hNS H7, T4 rev. 4) Code's half of the row's state ghost `γdr` at `x0` names the row's
state, and the row's half goes into the closing wand, which updates both to the unlink's outcome. -/
theorem dataKeepF_dbRemoved (h : WalH GF) (dd : GoString) (γc γo γoq γk γdr : GName) (R : Roots) (jd jm js i : Ino)
    (cdc cmc : DirCl) (hsc : NamesH) (x0 : Ino × DirCl × DataSub × bbolt.Data) {E : CoPset} (hE : ↑osShN ⊆ E)
    (hR : RootsOk h.R) (hjd : (dd, jd) ∈ h.R)
    (hjm : cdc.val jd (fun _ => True) go!"member" = some (.dir jm))
    (hjs : cmc.val jm (fun _ => True) go!"snap" = some (.dir js)) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      osSharedInv R -∗ dataKeepF h dd true false γc γo γoq γk γdr -∗ DirCl.own jd (1 : Qp).half cdc -∗
      DirCl.own jm (1 : Qp).half cmc -∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hsc -∗
      ghostVar γdr (1 : Qp).half x0 ={E}=∗
      DirCl.own jd (1 : Qp).half cdc ∗ DirCl.own jm (1 : Qp).half cmc ∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗
      ∃ (cd cm : DirCl) (Dd : bbolt.Data), ⌜x0 = (jd, cd, some (jm, cm, some (js, hsc)), Dd)⌝ ∗
      ghostVar γdr (1 : Qp).half x0 ∗
      (∀ o, osNames js (.except []) (DFrac.own (1 : Qp).half) (rmOutH js i hsc o) -∗ ghostVar γdr (1 : Qp).half x0 ==∗
        dataKeepF h dd true false γc γo γoq γk γdr ∗
        ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, rmOutH js i hsc o)) : DataSub), Dd)))) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hsi Hrow Hcdc Hcmc Hs Hx0
  imod dataKeepF_agree h dd true γc γo γoq γk γdr R jd jm js cdc cmc hsc hE hR hjd hjm hjs $$ Hsi Hrow Hcdc Hcmc Hs
    with ⟨%cd, %cm, %n, %Dd, %hp, Hcd, Hcm, Hsr, #Hn, Hdr, Hdb, Hcdc, Hcmc, Hs⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hx0 Hdr with %hx0
  subst hx0
  icases Hdb with (⟨%hok, Hdb, Hk⟩ | ⟨%hb, -⟩)
  rotate_left
  · cases hb
  imodintro
  iframe Hcdc Hcmc Hs Hsr
  iexists cd, cm, Dd
  isplitr; · ipureintro; rfl
  iframe Hx0
  iintro %o Hsr Hx0
  imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (js, rmOutH js i hsc o)) : DataSub), Dd)) γdr _ _
    $$ Hx0 Hdr with ⟨Hx0, Hdr⟩
  imodintro
  iframe Hx0
  iapply dataKeepF_close h dd true γc γo γoq γk γdr jd jm js cd cm (rmOutH js i hsc o) n Dd hjd
  iframe Hcd Hcm Hsr Hn Hdr
  isplitr
  · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, dataLeftH_rmOut jd cd jm cm js i hsc n true o hp.2.2.2⟩
  ileft
  isplitr
  · ipureintro; exact dbDurOk_rmOut js i hsc n o hok
  iframe Hk
  iapply dbKeepF_rmOut js i hsc n true Dd o
  iexact Hdb

/-- (hNS H7, F3 (b), at N3's `Fsync`) **`blank := false` once `db` is gone and committed**: code's half of the
snapshot directory's claim `hsc` has no `db` and every entry below a committed `n'` (the unlink's index, N3's post).
The bound moves to `max n n'`, every `db` write is below it (`dbDurOk`'s first disjunct), and the `db` row's state is
a fresh `none`. (hNS H7, T4 rev. 4) Code's half of the row's state ghost `γdr` moves with the row: its data `∅`. At any
`blank` (N3 rev. 6: case (C) reaches step 7 at `blank = false`), code's pending `γc` refuting the row's `dbOpenF` arm. -/
theorem dataKeepF_blankOff (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (R : Roots) (jd jm js : Ino)
    (cdc cmc : DirCl) (hsc : NamesH) (n' : Nat) (x0 : Ino × DirCl × DataSub × bbolt.Data) {E : CoPset}
    (hE : ↑osShN ⊆ E) (hR : RootsOk h.R)
    (hjd : (dd, jd) ∈ h.R)
    (hjm : cdc.val jd (fun _ => True) go!"member" = some (.dir jm))
    (hjs : cmc.val jm (fun _ => True) go!"snap" = some (.dir js))
    (hdb : hsc.cur !! go!"db" = none) (hnx : hsc.next ≤ n') :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      osSharedInv R -∗ osCommitLb n' -∗ dataKeepF h dd blank false γc γo γoq γk γdr -∗ DirCl.own jd (1 : Qp).half cdc -∗
      DirCl.own jm (1 : Qp).half cmc -∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hsc -∗
      ghostVar γdr (1 : Qp).half x0 -∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ={E}=∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
      DirCl.own jd (1 : Qp).half cdc ∗ DirCl.own jm (1 : Qp).half cmc ∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hsc ∗ dataKeepF h dd false false γc γo γoq γk γdr ∗
      ∃ (cd cm : DirCl), ghostVar γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), (∅ : bbolt.Data)))) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hsi #Hn' Hrow Hcdc Hcmc Hs Hx0 Hc
  imod dataKeepF_agree h dd blank γc γo γoq γk γdr R jd jm js cdc cmc hsc hE hR hjd hjm hjs $$ Hsi Hrow Hcdc Hcmc Hs
    with ⟨%cd, %cm, %n, %Dd, %hp, Hcd, Hcm, Hsr, #Hn, Hdr, Hdb, Hcdc, Hcmc, Hs⟩
  imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (js, hsc)) : DataSub), (∅ : bbolt.Data))) γdr _ _
    $$ Hx0 Hdr with ⟨Hx0, Hdr⟩
  imod osNames_histCoh R js (.except []) _ hsc hE $$ Hsi Hs with ⟨Hs, %hcoh⟩
  have hall : ∀ xe ∈ hsc.ents, xe.1 < max n n' := fun xe hxe => by
    have := hcoh.1 xe hxe; omega
  have hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hsc.ents → y < max n n' → K y) →
      hsc.valAfter js K go!"db" = none := by
    intro K hK
    rw [hcoh.2 K (fun xe hxe => hK xe.1 xe.2.1 xe.2.2 hxe (hall xe hxe)) _ (by simp [NameSet.Mem]), hdb]
  icases Hdb with (⟨-, -, Hk⟩ | ⟨-, Hop⟩)
  rotate_left
  · unfold dbOpenF
    icases Hop with ⟨%i0, %D, %KB, -, -, -, -, Hc', -⟩
    iexfalso
    ihave %Hv := dghostVar_valid_2 γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  imod dbKeepF_blankOff js hsc (max n n') hnone with Hdb
  imodintro
  iframe Hc Hcdc Hcmc Hs
  isplitr [Hx0]
  rotate_left
  · iexists cd, cm; iexact Hx0
  iapply dataKeepF_close h dd false γc γo γoq γk γdr jd jm js cd cm hsc (max n n') ∅ hjd
  isplitr
  · ipureintro
    exact ⟨hp.1, hp.2.1, hp.2.2.1, dataLeftH_blankOff jd cd _ n _ blank (Nat.le_max_left n n') hp.2.2.2⟩
  iframe Hcd Hcm Hsr Hdr
  isplitr
  · rcases Nat.le_total n n' with hle | hle
    · rw [Nat.max_eq_right hle]; iexact Hn'
    · rw [Nat.max_eq_left hle]; iexact Hn
  ileft
  iframe Hdb Hk
  ipureintro; left; intro xe hxe _; exact hall xe hxe

end row

end EtcdGrove
end Perennial
