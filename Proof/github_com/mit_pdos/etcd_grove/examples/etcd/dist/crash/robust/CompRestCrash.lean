/- Lean-first (no Rocq counterpart).

**The components at rest across a crash** (H7-restcrash, `I_comp_restCrash`, 2026-12-09): the disk `compDisk` of a
generation that never booted (the member's slot crashed holding it) gives the disk at the next generation, with the one
credit the rest crash has spent on the slot's later and nothing else: the WAL's closed files cross by the area's crash
(`walInv_crash`, through `compCrash_treeClosed`), the data directory by `dataIdle_crash_born` (the snapshot directory
raw at rest, `snapCrash.snapDirRaw_crash`, credit-free: option 1 of the restcrash credit finding), the image's
non-area rows by `compRestD_crash` (a fresh registry) and the WAL's crash image unchanged.

* `walRepC_born_rest`: a born WAL at rest is at rest (`m = |H|`), so its crash changes nothing (`walAbsCrash_of_rest`).
* `dataIdle_born_spine`: the born idle's durable spine `member/snap`, what the tree's crash reads.
* `compRestCrash_rowsI`: the image's area and data rows across the crash.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepC walAbsCrash WalAbs WalMeta DataAbs dataIdle dataCarry)

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A born WAL at rest is at rest**: `walRepC`'s saved arm has its mark at the history's length. -/
theorem walRepC_born_rest (L : GooseLocalGS GF) (a : WalA GF) (md : WalMeta) (c0 : StorContents)
    (H : List StorContents) (m : Nat) :
    walRepC (hG := ⟨G, atCtx L⟩) a (.made md (c0 :: H) m) ⊢
      walRepC (hG := ⟨G, atCtx L⟩) a (.made md (c0 :: H) m) ∗ ⌜m = (c0 :: H).length⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRepC]
  iintro ⟨%i, %σ, %id, %cid, %Hs, HK, Hh, %hp⟩
  isplitl [HK Hh]
  · iexists i, σ, id, cid, Hs
    iframe HK Hh
    ipureintro; exact hp
  ipureintro
  obtain ⟨-, hm, hH⟩ := hp
  rw [hH, Perennial.EtcdGrove.Robust.walReadsOf_length]; exact hm

/-- **The born idle's durable spine** (kept): the data directory's root `jd` and `member/snap`'s directory `J`. -/
theorem dataIdle_born_spine (L : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (d : DataAbs) :
    dataIdle L c cl true d ⊢ dataIdle L c cl true d ∗
      ∃ jd J : Fs.Ino, ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur (hG := ⟨G, atCtx L⟩) jd [go!"member", go!"snap"] J := by
  unfold dataIdle Perennial.EtcdGrove.Robust.dataIdleBorn
  simp only [↓reduceIte]
  iintro ⟨%hp, %jd, %J, %i0, %D, %hj, #Hsp, Hdn, Hcall, Hbk, Hraw⟩
  isplitl [Hdn Hcall Hbk Hraw]
  · isplitr; · ipureintro; exact hp
    iexists jd, J, i0, D
    isplitr; · ipureintro; exact hj
    iframe Hsp Hdn Hcall Hbk Hraw
  iexists jd, J
  isplitr; · ipureintro; exact hj.1
  iexact Hsp

/-- **The area's shared invariant at the section's instances** (`a.ext = Sf`; the other two are subsingletons). -/
theorem walAreaInv_shared (L : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf) :
    Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a ⊢ Fs.osSharedInv (L := atCtx L) a.R := by
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  simp only at hext ⊢
  subst hext
  obtain rfl : semOk = Of := Subsingleton.elim _ _
  obtain rfl : has = Hf := Subsingleton.elim _ _
  unfold Perennial.EtcdGrove.Robust.walAreaInv
  iintro ⟨-, #H⟩
  iexact H

/-- **The image's area and data rows across a crash at rest** (see the file header): from the area's invariants, the
crash, the born WAL at rest and the area's crash token, the next generation's `osInv`, the crash rest, and the data
directory at rest with its carry: at a new generation `W'` of the WAL's names, the same born WAL at rest, the token and
the area's invariants, and the data directory at rest at the same state, with its carry. No credit. -/
theorem compRestCrash_rowsI (L L' : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF) (d : DataAbs)
    (hcR : c.R = a.R) (hne : c.dd ≠ a.r) (hr : (a.r, a.jr) ∈ a.R) (hia : WalFs.InArea a.r a.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (md : WalMeta) (c0 : StorContents) (H : List StorContents) (m : Nat) :
    ⊢ Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      walRepC (hG := ⟨G, atCtx L⟩) a (.made md (c0 :: H) m) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      dataIdle L c cl true d -∗ dataCarry L c cl true d ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (D2 : List Fs.Ino), ⌜W'.roots = a.R⌝ ∗
        walRepC (hG := ⟨G, atCtx L'⟩) { a with W := W' } (.made md (c0 :: H) m) ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := W')) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L'⟩) { a with W := W' } ∗
        dataIdle L' c cl true d ∗ dataCarry L' c cl true d ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V' := by
  iintro #Hai #Hcr Hw Ht #Hos Hrest Hidle Hcar
  icases walRepC_born_rest L a md c0 H m $$ Hw with ⟨Hw, %hm⟩
  ihave Hw := Perennial.EtcdGrove.Robust.walRepC_closed (hG := ⟨G, atCtx L⟩) a md c0 H m $$ Hw
  icases Perennial.EtcdGrove.Robust.walClosedC_split (hG := ⟨G, atCtx L⟩) a md c0 H m $$ [Hw Ht]
    with ⟨%iw, %Hs, %ic, Hk, -⟩
  · isplitl [Hw]
    · iexact Hw
    · iexact Ht
  icases dataIdle_born_spine L c cl d $$ Hidle with ⟨Hidle, %jd, %J, %hd, #Hsp⟩
  have hsh := walAreaInv_shared L a hext
  rw [← hcR] at hsh
  ihave #HshL := hsh $$ Hai
  rw [hcR] at hd
  imod compCrash_treeClosed L L' a hext Q hQ V' c jd J hcR hd hne hr hia hsd hfs hrb henc iw Hs false ic
      (.made md (c0 :: H) m) $$ Hai Hcr Hk Hos Hrest Hsp
    with ⟨%W', %w', %D', %Js, %hW, Hrep, Hct, Hai', -, #Hsh', HJs, Hkept, Hsn, %hp, Hrest⟩
  obtain ⟨hV2, hwf, hcov, hlk, hD⟩ := hp
  have hw' : w' = .made md (c0 :: H) m := Perennial.EtcdGrove.Robust.walAbsCrash_of_rest hm hW.2
  subst hw'
  imod Perennial.EtcdGrove.Robust.dataIdle_crash_born Q L L' (D' ++ []) true V' Js c cl d hfs hV2 hwf hcov hlk
      hsd hfit hD $$ Hrest HshL Hsh' HJs Hkept Hsn Hidle Hcar
    with ⟨%D2, Hidle, Hcar, Hrest⟩
  imodintro
  iexists W', D2 ++ (D' ++ [])
  isplitr; · ipureintro; exact hW.1
  iframe Hrep Hct Hai' Hidle Hcar Hrest

end rest

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
