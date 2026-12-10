/-
**`bootstrapSnapshot`'s first start on a fresh member directory, from its `.lent` mode** (hNS H7 N2 B2-lent,
2026-12-09; ledger "N2 B2-lent"): what the spec's `fresh` arm said until the `.lent` mode replaced it, as a corollary
of `bootstrapSnapshot.spec` at the self-lend (`osNamesLendMk_own`). The member directory's claim on `snap` is lent to
the call by the caller itself; the call's post is rebuilt into the snapshot directory's free names and its right
(`bootSnap.snapDir_carve`, the backend's name free, every snapshot index's name free, `snap.snapDirOwn`) and the two
directories' restart rows (`srvRestartDirs`): the old fresh arm's steps without the Go calls
(`logs/h7/n2os/carve-sketch.md`). For `bootstrap.wp_proof`'s first start. Defs tier (a lemma over a spec). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import GooseLang.Ext.Fs.TreeSharedRoots

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapSnapshot(cfg)` at a first start, on the fresh member directory** (the former `fresh` arm of
`bootstrapSnapshot.spec`): the member directory fresh (`bootFs.dirFresh`) and the data directory's leftover lent
(`bootFs.dataLeft`) give the snapshotter, every snapshot index's name free, the backend's name free, the snapshot
directory's right and the two directories' restart rows. -/
theorem bootstrapSnapshot.spec_fresh (hS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Hfits : Fs.DirFits cfg.DataDir')
    (Hlen0 : cfg.DataDir'.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        bootFs.dirFresh (path.joinModel [cfg.DataDir', go!"member"]) ∗ bootFs.dataLeft cfg.DataDir' }}
      (App (Val (@! bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss;
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
        backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
        srvRestartDirs cfg.DataDir' }} := by
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [bootFs.dirFresh, backend.onFs_none hfs]
    iintro %Φ ⟨-, -, H, -⟩ -
    iexfalso; iexact H
  simp only [bootFs.dirFresh, bootFs.dataLeft, snapFreeAll, backend.fileFree, backend.fileFreeDur, snap.snapDirOwn,
    snap.snapDirOwnAt, srvRestartDirs, bootFs.restartDir, backend.onFs_some hfs]
  iintro %Φ ⟨#Hpkg, #Hzlg, Hdf, Hdl⟩ HΦ
  icases Hdf with ⟨%R, %j, %h, ⟨%hclean, %hmlen, %hcur⟩, #Hinv, #Hsh, #Hab, Hp, Hc, Hn⟩
  -- (AR-10 graceful rows, 2026-12-03) the data directory's leftover (`bootFs.dataLeft`)
  icases Hdl with ⟨%R', %Jd, %dqd, %hJd, ⟨%hdclean, %hdlen, %hdn⟩, #Hsh', Hpd, Hnd⟩
  -- the data directory's leftover is at the member directory's roots
  iapply Fs.wp_osSharedAgree (L := hG.goose_localGS) R R' _ rfl CoPset.subseteq_top _ $$ Hsh Hsh'
  iintro %hR
  subst R'
  have hsd := bootSnap.snapDirOf_child hclean
  imod Fs.osNames_split R j (.except []) [go!"snap"] h CoPset.subseteq_top $$ Hsh Hn with ⟨Hs, Hn⟩
  have hb : (Fs.NameSet.except []).inter [go!"snap"] = .only [go!"snap"] := by
    simp [Fs.NameSet.inter]
  rw [hb]
  -- (AR-10 graceful rows, 2026-12-03) the member directory's `.touch`, split off the rest of its names, for its
  -- `bootFs.restartDir`
  imod Fs.osNames_split R j ((Fs.NameSet.except []).diff [go!"snap"]) [go!".touch"]
    (h.restrict j ((Fs.NameSet.except []).diff [go!"snap"])) CoPset.subseteq_top $$ Hsh Hn with ⟨Hmt, -⟩
  have hb2 : ((Fs.NameSet.except []).diff [go!"snap"]).inter [go!".touch"] = .only [go!".touch"] := by
    first
      | decide
      | simp [Fs.NameSet.inter, Fs.NameSet.diff]
      | (simp [Fs.NameSet.inter, Fs.NameSet.diff]; decide)
  rw [hb2]
  -- the call lends itself the other halves of `snap`'s claim (`osNamesLendMk_own`)
  imod Fs.osNames_restrictCur R j (.only [go!"snap"]) _ _ CoPset.subseteq_top $$ Hsh Hs with ⟨Hs, %hrc⟩
  icases (Fs.osNames_join j _ _ _ _ (Qp.half_add_half 1)).2 $$ Hs with ⟨Hsq, Hsr⟩
  ihave #HLm := osNamesLendMk_own (GF := GF) j (.only [go!"snap"]) (1 : Qp).half go!"snap"
    (by simp [Fs.NameSet.Mem])
  have hS1 := hS cfg (.lent R j 1 (h.restrict j (.only [go!"snap"])) none (1 : Qp).half (1 : Qp).half
      (fun h' => iprop(Fs.osNames j (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h' ∗
        ⌜Fs.restrictN (.only [go!"snap"]) h'.cur = h'.cur⌝))
      (fun J hJ => Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ)) Hlen0 Hfits
  simp only [backend.onFs_some hfs] at hS1
  -- the rebuild below is an update: the call's post under one
  iapply wp_fupd
  wp_apply hS1 $$ [Hp Hc Hsq Hsr] as %ss ⟨#Hss, %hm', %J, %hJ, %n, %hpost, -, -, -, Hp, Hc, Hsq, ⟨Hsr, -⟩, HJq,
      HJr, #Hcm⟩
  · iframe Hp Hc Hsq Hsr; iframe #
    isimp only [bootSnapPre]
    ipureintro
    exact ⟨Qp.half_add_half 1, hrc, bootSnap.restrictN_none _ _ hcur _⟩
  obtain ⟨hJ1, -, -, -, hJ4, hJt, hJo, hJdb⟩ := hpost
  have hJ4' : ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n := by
    first
      | exact hJ4 trivial
      | exact hJ4
  have hJdb' : hJ.cur !! go!"db" = none := hJdb
  have hJn : ∀ b, hJ.cur !! b = none := by
    intro b
    cases hb : hJ.cur !! b with
    | none => rfl
    | some v =>
      have hm := hJo b (by rw [hb]; rfl)
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
      rcases hm with hm | hm
      · rw [hm, hJt] at hb; cases hb
      · rw [hm, hJdb'] at hb; cases hb
  ihave Hs := (Fs.osNames_join j _ _ _ hm' (Qp.half_add_half 1)).1 $$ [Hsq Hsr]
  · iframe
  ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  -- (AR-10 graceful rows, 2026-12-03) half the call permission and half the spine kept for the two directories'
  -- `bootFs.restartDir`s; the snapshot directory takes the other halves
  have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"]))
    (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ Hc with ⟨Hc, Hck⟩
  icases Fs.osCallPerm_child R _ go!"snap" _ j (1 : Qp).half $$ Hp Hc with ⟨Hp, Hc⟩
  have hsP := (Fs.osPathS_frac (GF := GF) R (path.joinModel [cfg.DataDir', go!"member"])
    (1 : Qp).half (1 : Qp).half j).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ Hp with ⟨Hp, Hpm⟩
  have hsN := (Fs.osNames_frac (GF := GF) j (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half hm').1
  rw [Qp.half_add_half] at hsN
  icases hsN $$ Hs with ⟨Hs, -⟩
  ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own (1 : Qp).half) j J hm' bootSnap.nameOk_snap hJ1 $$ Hp Hs
  rw [← hsd]
  -- the snapshot directory's claims
  imod bootSnap.snapDir_carve R cfg.DataDir' J (1 : Qp).half (1 : Qp).half hJ n Hfits hJn hJ4'
    $$ Hinv Hsh Hcm HpJ Hc HJ with ⟨Hdb, ⟨%F, %hF, HF⟩, %q', %qc', %h', Hp', Hc', Hrest, %hcur', %hnd'⟩
  -- (AR-10 graceful rows, 2026-12-03) the kept call permission split between the two directories (the data
  -- directory's key is the member directory's: one root)
  have hsK := (Fs.osCallPerm_split (GF := GF) (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"]))
    (1 : Qp).half.half (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsK
  icases hsK $$ Hck with ⟨Hck, Hckd⟩
  have hmem := bootSnap.memberDir_child hdclean
  ihave Hckd : Fs.osCallPerm (Fs.callKey R (Fs.child cfg.DataDir' go!"member")) (1 : Qp).half.half $$ [Hckd]
  · iapply Fs.osCallPerm_congr _ (congrArg (Fs.callKey R) hmem) $$ Hckd
  icases Fs.osCallPerm_unchild R cfg.DataDir' go!"member" dqd Jd _ $$ Hpd Hckd with ⟨Hpd, Hckd⟩
  imodintro
  iapply HΦ
  iframe Hss Hdb
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    exact hF
  isplitl [Hp' Hc' Hrest]
  · iexists J, h', config.snapDirOf cfg.DataDir', R, q', qc', n
    iframe Hinv Hsh Hp' Hc' Hrest Hcm
    ipureintro
    refine ⟨rfl, (fun b hb ht K hK J' h => by rw [hnd' b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
    by_cases ht : b = go!".touch"
    · subst ht; decide
    · exact absurd (hnd' b hb ht K hK) hne
  isplitl [Hpd Hckd Hnd]
  · iexists R, Jd, dqd, hJd, (1 : Qp).half.half
    iframe Hpd Hckd Hnd; iframe #
    isplitr
    · ipureintro; exact hdlen
    ileft; ipureintro; exact hdn
  iexists R, j, DFrac.own (1 : Qp).half,
    ((h.restrict j ((Fs.NameSet.except []).diff [go!"snap"])).restrict j (.only [go!".touch"])), (1 : Qp).half.half
  iframe Hpm Hck Hmt; iframe #
  isplitr
  · ipureintro; omega
  ileft; ipureintro
  exact bootSnap.restrictN_none _ _ (bootSnap.restrictN_none _ _ hcur) _

end fresh

end EtcdGrove
end Perennial
