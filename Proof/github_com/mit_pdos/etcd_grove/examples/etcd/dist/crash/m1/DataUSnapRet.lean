/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: `bootstrapSnapshot`'s return at a first start, the window-independent steps.** Ported from the
archive's `robust/DataSnapLend.lean` (origin/d4-hsc-integ): code's halves of `member` and `snap` discarded into the
durable spine (`codeSpine_discard`), and the new snapshot directory carved with its `db` claim kept
(`snapDir_carveDb`: the inputs of `snapDir_init`, the invariant's allocation; `bootstrap.go:215-256`).

Defs tier: lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapPure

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

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (the return, D30 (1)) **Code's halves of `member` and `snap` discarded into the durable spine**: code's half of the
data directory's claim on `member` (naming `jm`) and of the member directory's on `snap` (naming `js`), each with its
crash promise at the committed bound `n` (both `mkdir`s committed below `n`, Go: bootstrap.go:67 and :243 at ffcd2bf6,
`TouchDirAll`'s parent sync), become `osSpineDur jd [member, snap] js`, which `dataHalfKA` carries; the body keeps its
own halves (own ½ beside a discarded fraction). -/
theorem codeSpine_discard (jd jm js : Ino) (h1 h2 : NamesH) (n : Nat)
    (hc1 : h1.cur !! go!"member" = some (.dir jm)) (hc2 : h2.cur !! go!"snap" = some (.dir js))
    (hl1 : CrashLeaves h1 jd go!"member" (· = some (.dir jm)) n)
    (hl2 : CrashLeaves h2 jm go!"snap" (· = some (.dir js)) n) :
    ⊢ osCommitLb (GF := GF) n -∗ osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 -∗
      osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h2 ==∗
      osSpineDur jd [go!"member", go!"snap"] js := by
  iintro #Hlb H1 H2
  imod crashK.osNames_persist jd (.only [go!"member"]) _ _ $$ H1 with #H1
  imod crashK.osNames_persist jm (.only [go!"snap"]) _ _ $$ H2 with #H2
  imodintro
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

/-- (the return) **The new snapshot directory carved with its `db` claim kept**: as `bootSnap.snapDir_carve`, but the
claim on `db` is split off first and returned whole at its restricted history (the body's and code's halves of the
row's `db` claim, `dataSubRowA`/`R0`), the snapshot names free in every crash (`snapFreeAll`) and the rest of the
directory's names the program's right `snap.snapDirOwn`: `snapDir_initK`'s inputs. -/
theorem snapDir_carveDb [FsNoErrAll] (R : Roots) (dd : GoString) (J : Ino) (q qc : Qp) (h : NamesH) (n : Nat)
    (E : CoPset) (hE : ↑osShN ⊆ E) (hd : DirFits dd) (hcur : ∀ b, b ≠ go!"db" → h.cur !! b = none)
    (hn : ∀ xe ∈ h.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n) :
    ⊢ osInv (GF := GF) -∗ osSharedInv R -∗ osCommitLb n -∗
      osPathS R (config.snapDirOf dd) (DFrac.own q) J -∗
      osCallPerm (callKey R (config.snapDirOf dd)) qc -∗ osNames J (.except []) (DFrac.own 1) h ={E}=∗
      osNames J (.only [go!"db"]) (DFrac.own 1) (h.restrict J (.only [go!"db"])) ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf dd)) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf dd)) := by
  have hfs := backend.theFs_eq GF
  iintro #Hinv #Hsh #Hlb Hp Hc Hn
  imod Fs.osNames_splitAt R J go!"db" h hE $$ Hsh Hn with ⟨Hdb, Hr⟩
  have hnodup : (snap.allW64.map snap.snapDBName).Nodup := (List.nodup_cons.1 bootSnap.snapNames_nodup).2
  have hnotdb : ∀ b ∈ snap.allW64.map snap.snapDBName, b ∉ [go!"db"] := by
    intro b hb hm
    rw [List.mem_singleton] at hm
    subst hm
    exact (List.nodup_cons.1 bootSnap.snapNames_nodup).1 hb
  imod bootSnap.carveFree R (config.snapDirOf dd) J E hE n (snap.allW64.map snap.snapDBName)
    [go!"db"] q qc (h.restrict J (.except [go!"db"])) hnodup hnotdb
    (fun b hb => bootSnap.snapNames_ok hd b (List.mem_cons_of_mem _ hb))
    (fun b => by
      by_cases hb : b = go!"db"
      · subst hb; exact restrictN_lookup_not _ _ _ (by simp [NameSet.Mem])
      · show restrictN _ h.cur !! b = none
        rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem, hb])]; exact hcur b hb)
    (fun xe hxe b hb hw => by
      obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
      rw [← h1]
      exact hn xe' hxe' b (bootSnap.touch_not_snapName b (List.mem_cons_of_mem _ hb)) (h2 ▸ hw))
    $$ Hinv Hsh Hlb Hp Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hc', %he'⟩
  have hX : [go!"db"] ++ snap.allW64.map snap.snapDBName = snap.snapDirNames := rfl
  rw [hX]
  imod Fs.osNames_histCoh R J (.except snap.snapDirNames) (DFrac.own 1) h' hE $$ Hsh Hn'
    with ⟨Hn', %hcoh⟩
  have hnd : ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b = none := by
    intro b hb ht K hK
    rw [bootSnap.valAfter_committed hcoh hb (fun xe hxe hw => by
      obtain ⟨xe', hxe', h1, h2⟩ := he' xe hxe
      obtain ⟨xe2, hxe2, h3, h4, -⟩ := bootSnap.ents_of_restrict hxe'
      rw [← h1, ← h3]; exact hn xe2 hxe2 b ht (h4 ▸ h2 ▸ hw)) K hK]
    exact hc' b
  rw [BigSepL.bigSepL_map]
  icases bootSnap.sepL_toMap (fun i => backend.fileFreeDurF (GF := GF) (child (config.snapDirOf dd) (snap.snapDBName i)))
    snap.allW64 bootSnap.allW64_nodup $$ Hl with ⟨%F, %hF, HF⟩
  simp only [snapFreeAll, backend.fileFreeDur, snap.snapDirOwn, snap.snapDirOwnAt, backend.onFs_some hfs]
  try simp only [bootSnap.snapDBPath_child]
  imodintro
  iframe Hdb
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    intro i
    exact (hF i).2 (bootSnap.mem_allW64 i)
  iexists J, h'
  isplitl
  rotate_left
  · ipureintro; intro i; rw [hc']; simp
  iexists config.snapDirOf dd, R, q', qc', n
  iframe Hinv Hsh Hp' Hc' Hn' Hlb
  ipureintro
  refine ⟨rfl, (fun b hb ht K hK J' h => by rw [hnd b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
  by_cases ht : b = go!".touch"
  · subst ht; decide
  · exact absurd (hnd b hb ht K hK) hne

end iris

end Skel
end etcd_dist
end EtcdGrove
end Perennial
