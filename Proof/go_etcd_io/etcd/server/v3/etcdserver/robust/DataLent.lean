/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2 scaffolding; branch `robust-scaffold-data/2026-12-09`, not for landing).** The relation
between `bootstrapSnapshot`'s lent form and B2 (the coordinator's item (2): the caller rebuilding `fileFree`,
`snapFreeAll` and `snapDirOwn` from what `bootstrapSnapshot` leaves), as a lemma private to the data component: in the
component both functions run over the one representation (`dataRep`'s `first` sub-state), so the rebuild crosses no
contract (`notes/etcd-robust-plan.md` §2.3).

The lent form is the approved text (H7 N2, `logs/h7/n2os/bs-approved.lean`, with its amendment C1 (a),
`logs/h7/n2os/C1a.txt`), self-lent (`osNamesLendMk_own`): its post at `sn = none`, after the lend's halves are joined
(`Ld hm'` with the post's half of `jm`'s `.only [snap]`, `LdJ js hs` with the post's half of `js`'s `.except []`),
is the hypotheses below. Sizing: `logs/h7/n2os/carve-sketch.md`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section lent
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll]

/-- **B2 from the lent `bootstrapSnapshot`'s post, at a snapshot directory it made** (`sn = none`; private to the
component): the snapshot directory `js` (`member`'s `snap`, `hm'`), whose claim `hs` names nothing and whose entries
writing a name but `.touch` are below the commit bound `n` (C1 (a)), with half the member directory's path (the other
half the caller keeps for the member directory's `restartDir`; `osPathS_child` takes the path and the claim at one
fraction) and a share `qc` of its call permission, the member directory clean (`dirFresh`'s), give the backend's name
free (`backend.fileFree (backendPathOf dd)`), every snapshot index's name free in every crash (`snapFreeAll`) and the
program's right to the snapshot directory (`snap.snapDirOwn`): what `bootstrap`'s first start passes to
`bootstrapBackend` and the snapshotter. The steps of `bootstrapSnapshot.lean`'s fresh arm without the Go calls. -/
private theorem dataSnapLent_rebuild (R : Roots) (dd : GoString) (jm js : Ino) (qc : Qp) (hm' hs : NamesH) (n : Nat)
    (hd : DirFits dd) (hclean : cleanAbsPath (path.joinModel [dd, go!"member"]))
    (hsnap : hm'.cur !! go!"snap" = some (.dir js)) (hcur : ∀ b, hs.cur !! b = none)
    (hn : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n) :
    ⊢ osInv (GF := GF) -∗ osSharedInv R -∗ osCommitLb n -∗
      osPathS R (path.joinModel [dd, go!"member"]) (DFrac.own (1 : Qp).half) jm -∗
      osCallPerm (callKey R (path.joinModel [dd, go!"member"])) qc -∗
      osNames jm (.only [go!"snap"]) (DFrac.own 1) hm' -∗
      osNames js (.except []) (DFrac.own 1) hs ={⊤}=∗
      backend.fileFree (config.backendPathOf dd) ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf dd)) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf dd)) := by
  have hfs := backend.theFs_eq GF
  have hsd := bootSnap.snapDirOf_child hclean
  simp only [snapFreeAll, backend.fileFree, backend.fileFreeDur, snap.snapDirOwn, snap.snapDirOwnAt,
    backend.onFs_some hfs]
  iintro #Hinv #Hsh #Hlb Hp Hc Hm Hs
  have hsN := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half hm').1
  rw [Qp.half_add_half] at hsN
  icases hsN $$ Hm with ⟨Hm, -⟩
  icases Fs.osCallPerm_child R _ go!"snap" _ jm qc $$ Hp Hc with ⟨Hp, Hc⟩
  ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own (1 : Qp).half) jm js hm' bootSnap.nameOk_snap hsnap
    $$ Hp Hm
  rw [← hsd]
  imod bootSnap.snapDir_carve R dd js (1 : Qp).half qc hs n hd hcur hn $$ Hinv Hsh Hlb HpJ Hc Hs
    with ⟨Hdb, ⟨%F, %hF, HF⟩, %q', %qc', %h', Hp', Hc', Hrest, %hcur', %hnd'⟩
  imodintro
  iframe Hdb
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    exact hF
  iexists js, h'
  isplitl
  rotate_left
  · ipureintro; intro i; rw [hcur']; simp
  iexists config.snapDirOf dd, R, q', qc', n
  iframe Hinv Hsh Hp' Hc' Hrest Hlb
  ipureintro
  refine ⟨rfl, (fun b hb ht K hK J' h => by rw [hnd' b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
  by_cases ht : b = go!".touch"
  · subst ht; decide
  · exact absurd (hnd' b hb ht K hK) hne

end lent

end Robust
end EtcdGrove
end Perennial
