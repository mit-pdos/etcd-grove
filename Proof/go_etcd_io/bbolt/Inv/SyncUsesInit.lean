/-
`fdatasync`'s uses by `DB.init` in crash mode, as lemmas over its one spec (#88; `Inv/SyncUses.lean`
has the others, and why): `fdatasync.wp_I`, `fdatasync.wp_ID`, over `bFileI` (`Inv/BFileInit.lean`).
Apart from `SyncUses` so that its other users do not import `BFileInit`'s cone.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.SyncUses
public import Proof.go_etcd_io.bbolt.Inv.BFileInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section usesInit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- `bFileI`'s bytes and tokens as one range from 0 (the whole file). -/
theorem bFileI_ranges (p : BFile) (c : CsN) (hc : p.cs = some c) (m : OsMeta) (bs : List ByteG)
    (hbl : bs.length = m.size) :
    osBytes (GF := GF) p.ino 0 (DFrac.own (1 : Qp).half) bs ∗
      ([∗list] k ∈ List.range' 0 m.size, ghostMapElem (K := Nat) (V := Unit) c.ex k (DFrac.own 1) ()) ⊣⊢
    bRanges p [(0, bs)] := by
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  refine Iris.BI.BiEntails.trans ?_ (bRanges_single p 0 bs).symm
  refine Iris.BI.BiEntails.trans ?_ (bBytes_os p 0 (DFrac.own 1) bs).symm
  rw [hdq]
  unfold bGhost; rw [hc]; dsimp only
  rw [hbl]; exact ⟨.rfl, .rfl⟩

/-- **`fdatasync(db)`, `init`'s first sync in crash mode** (B7, `DB.init` in crash mode): the file four
pages; the phase stays `init` (`fdatasync.spec` at `bFileI`'s share, `a = a' = initA`, the whole file
one range, `bDur_sync_init`). -/
theorem fdatasync.wp_I (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (m : OsMeta) (bs : List ByteG) (dqf dq : DFrac),
    p.cs = some c → bNsOk p → m.size = 16384 →
    (∀ b, 8192 ≤ b → b < 16384 → (bs[b]?).map Prod.fst = some (initByte b)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bFileI p c m bs }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
        bFileI p c m.synced (bs.map (fun x => durB x.1)) }} := by
  intro db f fd p c m bs dqf dq hc hns hsz hpg
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, Hf, Hfo, Hfd, Hm⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  iunfold bFileI at Hm
  icases Hm with ⟨Hown, Hb, Ha, Hg, %hfs⟩
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ initA ⊤
    CoPset.subseteq_top $$ Hci Hown with ⟨Hown, %Hok⟩
  have hbl : bs.length = m.size := (Hok.1 hfs).1.1
  ihave HR := (bFileI_ranges p c hc m bs hbl).1 $$ [Hb Hg]
  · iframe
  have hpr : syncPrem (GF := GF) p initA initA m bs [(0, bs)] := by
    intro c' hc'
    rw [hc] at hc'; cases hc'
    refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_, ⟨.rfl, .rfl⟩⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; show 0 + bs.length ≤ _; omega
    · intro b hb _ _
      left; exact ⟨(0, bs), List.mem_cons_self, by show 0 ≤ b ∧ b < 0 + bs.length; omega⟩
    · intro hD'
      exact bDur_sync_init initA rfl m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD') hsz
        (by simpa using hpg)
  ihave HW : bWShare p initA m bs $$ [Hown Ha]
  · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
  iapply fdatasync.wp_H0 h db f fd p initA initA m bs [(0, bs)] dqf dq hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, -, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  obtain ⟨-, -, -, hsy⟩ := hm
  obtain ⟨rfl, rfl⟩ := hsy (Or.inl (by rw [hc]; exact fun h => nomatch h))
  rw [bWShare_some hc]
  icases HW with ⟨Hown, Ha, -⟩
  have hbl' : (bs.map (fun x => durB x.1)).length = m.synced.size := by
    rw [List.length_map, hbl]; rfl
  ihave HR := (bFileI_ranges p c hc m.synced _ hbl').2 $$ [HR]
  · simp only [rDur, List.map_cons, List.map_nil]; iexact HR
  icases HR with ⟨Hb, Hg⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  isplitr
  · ipureintro; exact he
  unfold bFileI
  iframe Hown Hb Ha Hg
  ipureintro; exact hfs

/-- **`fdatasync(db)`, `init`'s second sync in crash mode** (B7): the file `initImg`'s bytes: the crash
invariant's value idle at `initC` afterwards, bbolt's shares the idle ones (`bMeta`, `bBytes`;
`fdatasync.spec` at `bFileI`'s share, `a' := initDoneA`, `bDur_init_done`, `bR_same` both ways). -/
theorem fdatasync.wp_ID (h : fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (m : OsMeta) (bs : List ByteG) (dqf dq : DFrac),
    p.cs = some c → bNsOk p → m.size = 16384 →
    (∀ b < 16384, (bs[b]?).map Prod.fst = some (initByte b)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
        bFileI p c m bs }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
        osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
        bMeta p initC [] m.synced ∗ bBytes p 0 (DFrac.own 1) (bs.map (fun x => durB x.1)) }} := by
  intro db f fd p c m bs dqf dq hc hns hsz himg
  iintro %Φ ⟨#Hpk, #Hos, #Hinv, Hf, Hfo, Hfd, Hm⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  iunfold bFileI at Hm
  icases Hm with ⟨Hown, Hb, Ha, Hg, %hfs⟩
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ initA ⊤
    CoPset.subseteq_top $$ Hci Hown with ⟨Hown, %Hok⟩
  have hbl : bs.length = m.size := (Hok.1 hfs).1.1
  ihave HR := (bFileI_ranges p c hc m bs hbl).1 $$ [Hb Hg]
  · iframe
  have hpr : syncPrem (GF := GF) p initA initDoneA m bs [(0, bs)] := by
    intro c' hc'
    rw [hc] at hc'; cases hc'
    refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; show 0 + bs.length ≤ _; omega
    · intro b hb _ _
      left; exact ⟨(0, bs), List.mem_cons_self, by show 0 ≤ b ∧ b < 0 + bs.length; omega⟩
    · intro hD'
      exact bDur_init_done initA rfl m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD') hsz
        (by simpa using himg)
    · exact ⟨bR_same c.cg initA initDoneA rfl rfl (BRInit.of_ne (by intro h; cases h)),
        bR_same c.cg initDoneA initA rfl rfl brInit_initA⟩
  ihave HW : bWShare p initA m bs $$ [Hown Ha]
  · rw [bWShare_some hc]; iframe; ipureintro; exact hfs
  iapply fdatasync.wp_H0 h db f fd p initA initDoneA m bs [(0, bs)] dqf dq hns hpr $$ [Hf Hfo Hfd HW HR]
  · iframe; iframe #
  inext
  iintro %err ⟨Hf, Hfo, Hfd, Hr⟩
  icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, -, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  obtain ⟨-, -, -, hsy⟩ := hm
  obtain ⟨rfl, rfl⟩ := hsy (Or.inl (by rw [hc]; exact fun h => nomatch h))
  rw [bWShare_some hc]
  icases HW with ⟨Hown, Ha, -⟩
  iapply HΦ
  iframe Hf Hfo Hfd
  isplitr
  · ipureintro; exact he
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc initC [] m.synced (bs.map (fun x => durB x.1)) initDoneA
      ⟨rfl, rfl, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  simp only [rDur, List.map_cons, List.map_nil]
  iapply (bRanges_single p 0 _).1 $$ HR

end usesInit

end bbolt
end EtcdGrove
end Perennial
