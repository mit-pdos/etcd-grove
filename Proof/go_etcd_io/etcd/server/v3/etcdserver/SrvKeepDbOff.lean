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

end EtcdGrove
end Perennial
