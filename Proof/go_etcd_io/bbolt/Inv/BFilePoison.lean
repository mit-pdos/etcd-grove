/-
bbolt's file while `Open` poisons an invalid meta slot (T1b, bbolt `c7bf5a9`'s
`DB.poisonInvalidMeta`; Lean-first, no Rocq counterpart). The crash invariant's phase `poison`
(`Crash/Poison.lean`):

* `bMetaPz p C pg L m`: the writer's whole share from the poisoning's start to `Open`'s `fdatasync`,
  the crash invariant's value poisoning the slot `pzSlot C` of the committed state `C` with the page
  `pg` (`bMeta`'s, phase `poison`, its poisoned image `pg` at that slot).
* `bMeta_poison`: the start (ghost), from `bMeta p C [] m` with the size not moved since the last
  sync, for a page `PzPg C pg` (`bDur_poison_start`); the crash invariant's client resource moves
  with the value (`bR_toCur`: the value's previous state is set to its current one).
* `wp_bWritePoisonC`: the page's `WriteAt` in crash mode (`os.File.WriteAt.specCrashILR`, the
  obligation from `bDur_write_poison`); it lands whole (crash mode records `FsNoErr`).
* `wp_bFdatasyncPz`: `Open`'s `fdatasync` in crash mode (`syscall.Fdatasync.specCrashILAR`: the value
  moves to idle at `C.setSlot (pzSlot C) pg` as the sync lands, `bDur_sync_poison`), back to
  `bMeta p (C.setSlot (pzSlot C) pg) [] m'`: the same data and txid (`treeData_setSlot`).
-/
module

public import Proof.go_etcd_io.bbolt.Inv.BFileCommit
public import Proof.go_etcd_io.bbolt.Crash.Poison

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open Iris Iris.BI Iris.ProofMode

/-! ## Bytes replaced -/

theorem replaceBytes_getElem?_pz (X pg : List w8) (a b : Nat) (h : a + pg.length ≤ X.length) :
    (replaceBytes X a pg)[b]? = if a ≤ b ∧ b < a + pg.length then pg[b - a]? else X[b]? := by
  unfold replaceBytes
  have hta : (X.take a).length = a := by simp; omega
  by_cases h1 : b < a
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      List.getElem?_take, if_pos h1, if_neg (by omega)]
  · by_cases h2 : b < a + pg.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hta,
        if_pos ⟨by omega, h2⟩]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, if_neg (by omega)]
      simp only [List.length_append, hta]
      congr 1; omega

theorem xb_replaceBytes (X pg : List w8) (a b : Nat) (h : a + pg.length ≤ X.length) :
    xb (replaceBytes X a pg) b =
      if a ≤ b ∧ b < a + pg.length then xb pg (b - a) else xb X b := by
  show (replaceBytes X a pg).getD b 0 = _
  rw [List.getD_eq_getElem?_getD, replaceBytes_getElem?_pz X pg a b h]
  split
  · show _ = List.getD _ _ 0; rw [List.getD_eq_getElem?_getD]
  · show _ = List.getD _ _ 0; rw [List.getD_eq_getElem?_getD]

theorem bytesAt_replaceBytes (X pg : List w8) (a : Nat) (h : a + pg.length ≤ X.length) :
    bytesAt (replaceBytes X a pg) a pg.length = pg := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < pg.length
  · rw [bytesAt_getElem? _ _ _ _ hk, replaceBytes_getElem?_pz X pg a _ h,
      if_pos ⟨by omega, by omega⟩, show a + k - a = k by omega]
  · rw [List.getElem?_eq_none (by simp [bytesAt]; omega), List.getElem?_eq_none (by omega)]

section res
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The client resource, to a state whose previous state is its current one -/

omit go_gctx sem in
/-- **`bR` at a state of the same data and txid whose previous state is its current one.** -/
theorem bR_toCur (g : CsG) (a a' : BAbs) (hd : treeData a'.cur = treeData a.cur)
    (ht : a'.cur.txid = a.cur.txid) (hp' : a'.prev = a'.cur) (hi' : a'.phase ≠ .init) :
    bR (GF := GF) g a ⊢ bR g a' := by
  unfold bR bRFacts
  rw [hp', hd, ht]
  iintro ⟨Hv, ⟨%H, %y, Hh, Hy, %Hf⟩, Hr⟩
  iframe Hv Hr
  iexists H, y; iframe; ipureintro
  obtain ⟨hc, -, hle, hy, hpc, -⟩ := Hf
  refine ⟨hc, hc, hle, ?_, .inr rfl, BRInit.of_ne hi'⟩
  rcases hpc with h | h
  · omega
  · rw [h] at hy; exact hy

omit go_gctx sem in
/-- `bR_toCur` both ways, between states whose previous state is their current one. -/
theorem bR_cur (g : CsG) (a a' : BAbs) (hd : treeData a'.cur = treeData a.cur)
    (ht : a'.cur.txid = a.cur.txid) (hp : a.prev = a.cur) (hp' : a'.prev = a'.cur)
    (hi : a.phase ≠ .init) (hi' : a'.phase ≠ .init) : bR (GF := GF) g a ⊣⊢ bR g a' :=
  ⟨bR_toCur g a a' hd ht hp' hi', bR_toCur g a' a hd.symm ht.symm hp hi⟩

/-! ## The share while poisoning -/

/-- **The writer's whole share while `Open` poisons** (see the file header). -/
def bMetaPz (p : BFile) (C : CommitSt) (pg : List w8) (L : List (Nat × Nat)) (m : OsMeta) :
    IProp GF :=
  match p.cs with
  | none => osMeta p.ino (DFrac.own 1) m
  | some c => iprop(osMeta p.ino (DFrac.own (1 : Qp).half) m ∗
      ghostMapAuth (K := Nat) (V := Unit) c.ex 1 (exMap m.size) ∗
      ∃ (bs : List ByteG) (a : BAbs), csTokI c.g c.ga a (⟨m, bs, 0, 0, .idle⟩ : CSt) ∗
        ⌜(⟨m, bs, 0, 0, .idle⟩ : CSt).Wf ∧ a.phase = .poison ∧ a.cur = C ∧ a.prev = C ∧
          bytesAt a.xprev (4096 * pzSlot C) 4096 = pg ∧ DurOut L bs ∧ FsNoErr⌝)

omit go_gctx sem in
instance bMetaPz_timeless (p : BFile) (C : CommitSt) (pg : List w8) (L : List (Nat × Nat))
    (m : OsMeta) : Timeless (bMetaPz (GF := GF) p C pg L m) := by
  unfold bMetaPz
  cases p.cs with
  | none => dsimp only; unfold osMeta; infer_instance
  | some c => dsimp only; unfold osMeta csTokI; infer_instance

/-- The facts `bMetaPz` keeps beside the token, in crash mode. -/
def bMetaPzF (C : CommitSt) (pg : List w8) (L : List (Nat × Nat)) (bs : List ByteG) (a : BAbs) :
    Prop :=
  a.phase = .poison ∧ a.cur = C ∧ a.prev = C ∧ bytesAt a.xprev (4096 * pzSlot C) 4096 = pg ∧
    DurOut L bs ∧ FsNoErr

omit go_gctx sem in
theorem bMetaPz_own (p : BFile) (c : CsN) (hc : p.cs = some c) (C : CommitSt) (pg : List w8)
    (L : List (Nat × Nat)) (m : OsMeta) :
    bMetaPz (GF := GF) p C pg L m ⊢ ∃ (bs : List ByteG) (a : BAbs),
      csOwnIL (GF := GF) p.ino c.g c.ga ⟨m, bs, 0, 0, .idle⟩ a ∗
      ghostMapAuth (K := Nat) (V := Unit) c.ex 1 (exMap m.size) ∗ ⌜bMetaPzF C pg L bs a⌝ := by
  unfold bMetaPz; rw [hc]; dsimp only
  iintro ⟨Hm, Ha, %bs, %a, Ht, %Hf⟩
  iexists bs, a
  iframe Ha
  isplitl [Ht Hm]
  · unfold csOwnIL csOwnL; iframe; ipureintro; exact ⟨Hf.1, rfl, rfl, rfl⟩
  ipureintro; exact Hf.2

omit go_gctx sem in
theorem bMetaPz_of_own (p : BFile) (c : CsN) (hc : p.cs = some c) (C : CommitSt) (pg : List w8)
    (L : List (Nat × Nat)) (m : OsMeta) (bs : List ByteG) (a : BAbs) (hf : bMetaPzF C pg L bs a) :
    csOwnIL (GF := GF) p.ino c.g c.ga ⟨m, bs, 0, 0, .idle⟩ a ∗
      ghostMapAuth (K := Nat) (V := Unit) c.ex 1 (exMap m.size) ⊢ bMetaPz p C pg L m := by
  unfold bMetaPz; rw [hc]; dsimp only
  unfold csOwnIL csOwnL
  iintro ⟨⟨Ht, Hm, %Hl⟩, Ha⟩
  iframe Hm Ha
  iexists bs, a
  iframe Ht
  ipureintro; exact ⟨Hl.1, hf⟩

/-! ## The start -/

/-- **The poisoning's start in crash mode** (see the file header): from `bMeta p C [] m`, the size
not moved since the last sync, for the poisoned page `pg` (`PzPg`). -/
theorem bMeta_poison (p : BFile) (c : CsN) (hc : p.cs = some c) (C : CommitSt) (m : OsMeta)
    (pg : List w8) (hpg : PzPg C pg) (hlo : m.lo = m.size) (hhi : m.hi = m.size) :
    ⊢ bCsInv (GF := GF) p -∗ bMeta p C [] m ={⊤}=∗ bMetaPz p C pg [] m := by
  iintro #Hinv Hm
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMeta_own p c hc C [] m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hdur, hfs, -⟩ := Hf
  subst hcur
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤
    CoPset.subseteq_top $$ Hci Hown with ⟨Hown, %Hok⟩
  have hI := (bDur_idle_iff hph).1 (Hok.1 hfs)
  have hR := hI.2.1
  have h3 := refImg_hwm hR
  have hXl := hR.len
  have hj2 : pzSlot a.cur < 2 := Nat.mod_lt _ (by omega)
  have hpl := hpg.1
  have hin : 4096 * pzSlot a.cur + pg.length ≤ a.xcur.length := by
    rw [hpl]; have := Nat.mul_le_mul_right 4096 h3; omega
  have hXnl : (replaceBytes a.xcur (4096 * pzSlot a.cur) pg).length = a.xcur.length :=
    replaceBytes_length _ _ _ hin
  have hxn := fun b => xb_replaceBytes a.xcur pg (4096 * pzSlot a.cur) b hin
  rw [hpl] at hxn
  obtain ⟨hag, hmix⟩ := pzImg_facts hR hpg hXnl hxn
  have hD' := bDur_poison_start ⟨a.cur, a.cur, a.xcur, a.xprev, .idle⟩ rfl ⟨m, bs, 0, 0, .idle⟩ rfl
    ((bDur_idle_iff rfl).2 hI) (replaceBytes a.xcur (4096 * pzSlot a.cur) pg) hXnl hag hmix hlo hhi
  imod csOwnILR_upd (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a
    (⟨a.cur, a.cur, a.xcur, replaceBytes a.xcur (4096 * pzSlot a.cur) pg, .poison⟩ : BAbs) ⊤
    CoPset.subseteq_top (fun _ _ => hD') iprop(emp) $$ Hci Hown [] with ⟨Hown, -⟩
  · iintro HR
    imodintro
    isplitl [HR]
    · iapply (bR_toCur c.cg a
        (⟨a.cur, a.cur, a.xcur, replaceBytes a.xcur (4096 * pzSlot a.cur) pg, .poison⟩ : BAbs)
        rfl rfl rfl (by intro h; cases h))
      iexact HR
    · iempintro
  imodintro
  iapply bMetaPz_of_own p c hc a.cur pg [] m bs
    (⟨a.cur, a.cur, a.xcur, replaceBytes a.xcur (4096 * pzSlot a.cur) pg, .poison⟩ : BAbs)
    ⟨rfl, rfl, rfl, by have e := bytesAt_replaceBytes _ _ _ hin; rw [hpl] at e; exact e,
      fun k x h _ => hdur k x h (fun r hr => by cases hr), hfs⟩ $$ [Hown Ha]
  iframe

/-! ## The poisoned page's write -/

variable [os.Assumptions] in
/-- **The poisoned page's `WriteAt` in crash mode** (see the file header): the page at slot
`pzSlot C`, inside the file; it lands whole, the range joining the ranges since the last sync. -/
theorem wp_bWritePoisonC (hWC : os.File.WriteAt.specCrashILR (GF := GF) (hG := hG))
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (pg : List w8)
    (dqs : DFrac) (off : w64) (dq : DFrac) (d : OsFd) (p : BFile) (c : CsN) (hc : p.cs = some c)
    (C : CommitSt) (m : OsMeta) (xs : List ByteG)
    (hd : d.ino = p.ino) (hwr : d.writable = true) (h0 : 0 ≤ off.toInt) (hns : bNsOk p)
    (hoff : off.toNat = 4096 * pzSlot C) (hdl : pg.length = 4096) (hxl : xs.length = 4096) :
    {{ osInv (GF := GF) ∗ bCsInv p ∗ os.ownFile (GF := GF) f fd name dqf ∗ sl ↦*{dqs} pg ∗
        osFd (GF := GF) fd dq d ∗ bMetaPz p C pg [] m ∗ bBytes p off.toNat (DFrac.own 1) xs ∗
        mcellsAny (GF := GF) m.maps off.toNat (off.toNat + pg.length) }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteAt")) (Val #sl))
        (Val #off))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜n = W64 4096 ∧ err = interface.nil⌝ ∗
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} pg ∗ osFd fd dq d ∗
        mcellsAny m.maps off.toNat (off.toNat + pg.length) ∗
        ∃ (m' : OsMeta) (ys : List ByteG), ⌜m'.size = m.size ∧ m'.maps = m.maps ∧
            ys.map Prod.fst = pg⌝ ∗
          bMetaPz p C pg [(off.toNat, 4096)] m' ∗ bBytes p off.toNat (DFrac.own 1) ys }} := by
  iintro %Φ ⟨#Hos, #Hinv, Hf, Hsl, Hfd, Hm, Hxs, Hc⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMetaPz_own p c hc C pg [] m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hprev, hpgx, hdur, hfs⟩ := Hf
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    $$ Hci Hown with ⟨Hown, %Hok⟩
  have hD : BDur a ⟨m, bs, 0, 0, .idle⟩ := Hok.1 hfs
  have hW0 : BWf ⟨m, bs, 0, 0, .idle⟩ := hD.1
  have hbl : bs.length = m.size := hW0.1
  have hPk := ((bDur_poison_iff hph).1 hD).2
  have h3 := refImg_hwm hPk.1
  have hXl := hPk.1.len
  have hXnl := hPk.2.1
  have hsz : 12288 ≤ m.size := by
    have := Nat.mul_le_mul_right 4096 h3
    have : a.cur.hwm * 4096 ≤ m.lo := hPk.2.2.2.2.2.2.2.1
    have : m.lo ≤ m.size := hW0.2.2.1
    omega
  have hp2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  have hin : off.toNat + pg.length ≤ m.size := by omega
  icases (bBytes_os p off.toNat (DFrac.own 1) xs).1 $$ Hxs with ⟨Hxs, Hg⟩
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  rw [hdq]
  have hdat : ∀ k < 4096, pg.getD k 0 = xb a.xprev (4096 * pzSlot a.cur + k) := by
    intro k hk
    rw [← hpgx, hcur, bytesAt_getD _ _ _ hk (by rw [hXnl]; rw [hcur] at h3 hXl; omega)]
  have hR0 : ∀ nn m' bs', WReach m bs off.toNat pg nn m' bs' →
      WReach m bs (4096 * pzSlot a.cur) pg nn m' bs' := by
    intro nn m' bs' h; rw [hcur, ← hoff]; exact h
  have hobl : ∀ nn m' bs', WReach m bs off.toNat pg nn m' bs' →
      bCsOk a ⟨m', bs', 0, 0, .idle⟩ ∧ (nn < pg.length → ∀ t n,
        PwFresh m' bs' (off.toNat + nn) (pg.drop nn) n →
        bCsOk a ⟨m', bs', 0, 0, .write t (off.toNat + nn) (pg.drop nn) n⟩) := by
    intro nn m' bs' h
    have hw := bDur_write_poison a hph pg hdl hdat m bs 0 0 hD nn m' bs' (hR0 nn m' bs' h)
    refine ⟨fun _ => hw.1, fun hl t n hfr _ => ?_⟩
    have e1 : 4096 * pzSlot a.cur = off.toNat := by rw [hcur, hoff]
    have := hw.2 hl t n (by rw [e1]; exact hfr)
    rw [e1] at this; exact this
  iapply (hWC f fd name dqf sl pg dqs off dq d c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) a m bs xs hd hwr h0
      hin (by have : maxBytes = 0xffffffff000 := rfl; omega) (by omega) (by omega) (by omega)
      (by omega) (hns c hc) hobl) $$ [Hf Hsl Hfd Hown Hxs Hc]
  · iframe; iframe #
  inext
  iintro %n %err ⟨Hf, Hsl, Hfd, Hc, %nn, %m', %bs', %Hr, Hown, Hys⟩
  obtain ⟨hxs, hR, hres⟩ := Hr
  rcases hres with ⟨hn, herr, hnn, hsz', hmaps, hvals⟩ | ⟨-, -, hne⟩
  rotate_left
  · exact absurd hfs hne
  subst hn herr hnn
  iapply HΦ $$ %(W64 pg.length) %interface.nil
  obtain ⟨-, -, -, hl', -, hout, -⟩ := wreach_inside hR hin hbl hW0.2.2.1 hW0.2.2.2
  have hyl : ((bs'.drop off.toNat).take pg.length).length = pg.length := by
    simp only [List.length_take, List.length_drop]; omega
  have hdo : DurOut [(off.toNat, 4096)] bs' := by
    intro k x hk hko
    have hk' := hko (off.toNat, 4096) List.mem_cons_self
    rw [hout k (by rw [hdl]; simpa using hk')] at hk
    exact hdur k x hk (fun r hr => by cases hr)
  isplitr
  · ipureintro; exact ⟨by rw [hdl]; rfl, rfl⟩
  iframe Hf Hsl Hfd Hc
  iexists m', (bs'.drop off.toNat).take pg.length
  isplitr
  · ipureintro; exact ⟨hsz', hmaps, wrote_vals bs' off.toNat pg (by omega) hvals⟩
  isplitl [Hown Ha]
  · iapply bMetaPz_of_own p c hc C pg [(off.toNat, 4096)] m' bs' a
      ⟨hph, hcur, hprev, hpgx, hdo, hfs⟩ $$ [Hown Ha]
    rw [hsz']; iframe
  iapply (bBytes_os p off.toNat (DFrac.own 1) _).2
  rw [hdq, hyl]
  iframe Hys
  rw [show pg.length = xs.length by omega]
  iexact Hg

/-! ## `Open`'s sync -/

/-- **`Open`'s `fdatasync` after the poisoning, in crash mode** (see the file header): the poisoned
page's bytes (its slot, written whole) the only ones not durable; the value moves to idle at
`C.setSlot (pzSlot C) pg`. -/
theorem wp_bFdatasyncPz (hSA : syscall.Fdatasync.specCrashILAR (GF := GF) (hG := hG))
    (fd : w64) (dq : DFrac) (d : OsFd) (p : BFile) (c : CsN) (hc : p.cs = some c)
    (C : CommitSt) (pg : List w8) (m : OsMeta) (o : Nat) (ys : List ByteG) (hd : d.ino = p.ino)
    (hns : bNsOk p) (ho : o = 4096 * pzSlot C) (hys : ys.map Prod.fst = pg) :
    {{ osInv (GF := GF) ∗ bCsInv p ∗ osFd (GF := GF) fd dq d ∗ bMetaPz p C pg [(o, 4096)] m ∗
        bBytes p o (DFrac.own 1) ys }}
      (App (Val (@! syscall.Fdatasync)) (Val #fd))
    {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗ ⌜e = 0⌝ ∗
        ∃ (m' : OsMeta) (ys' : List ByteG), bMeta p (C.setSlot (pzSlot C) pg) [] m' ∗
          bBytes p o (DFrac.own 1) ys' ∗
          ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ ys'.map Prod.fst = ys.map Prod.fst⌝ }} := by
  iintro %Φ ⟨#Hos, #Hinv, Hfd, Hm, Hys⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  icases bMetaPz_own p c hc C pg [(o, 4096)] m $$ Hm with ⟨%bs, %a, Hown, Ha, %Hf⟩
  obtain ⟨hph, hcur, hprev, hpgx, hdur, hfs⟩ := Hf
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    $$ Hci Hown with ⟨Hown, %Hok⟩
  have hD : BDur a ⟨m, bs, 0, 0, .idle⟩ := Hok.1 hfs
  have hbl : bs.length = m.size := hD.1.1
  have hPk := ((bDur_poison_iff hph).1 hD).2
  have hRc := hPk.1
  have h3 := refImg_hwm hRc
  have hXl := hRc.len
  have hXnl := hPk.2.1
  have hsz : 12288 ≤ m.size := by
    have := Nat.mul_le_mul_right 4096 h3
    have : a.cur.hwm * 4096 ≤ m.lo := hPk.2.2.2.2.2.2.2.1
    have : m.lo ≤ m.size := hD.1.2.2.1
    omega
  have hp2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  rw [hcur] at h3 hXl
  have hpl : pg.length = 4096 := by rw [← hpgx]; exact bytesAt_length' _ _ _ (by omega)
  have hyl : ys.length = 4096 := by
    have := congrArg List.length hys; simp only [List.length_map] at this
    rw [this, hpl]
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  let R : List (Nat × List ByteG) := [(o, ys)]
  have hin : ∀ r ∈ R, r.1 + r.2.length ≤ m.size := by
    intro r hr; simp only [R, List.mem_singleton] at hr; subst hr; show o + ys.length ≤ _; omega
  ihave HR : bRanges p R $$ [Hys]
  · unfold bRanges; simp only [R]; iapply BigSepL.bigSepL_singleton.2; iexact Hys
  icases (bRanges_os p R).1 $$ HR with ⟨HR, HG⟩
  rw [hdq]
  imod ranges_agree c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) ⟨m, bs, 0, 0, .idle⟩ a ⊤ CoPset.subseteq_top
    (DFrac.own (1 : Qp).half) R (fun r hr => by show _ ≤ bs.length; rw [hbl]; exact hin r hr)
    $$ Hci Hown HR with ⟨Hown, HR, %hag⟩
  have hdisj : RDisj R := List.pairwise_singleton _ _
  have hruns : ∀ r ∈ R, r.1 + r.2.length ≤ bs.length ∧ r.2 = (bs.drop r.1).take r.2.length :=
    fun r hr => ⟨by rw [hbl]; exact hin r hr, hag r hr⟩
  have hys' : ys = (bs.drop o).take 4096 := by
    have := hag (o, ys) List.mem_cons_self; rw [hyl] at this; exact this
  ihave HR := (ranges_mask p.ino (DFrac.own (1 : Qp).half) bs R hruns hdisj).1 $$ HR
  have hw : ∀ k < 4096, (bs[4096 * pzSlot a.cur + k]?).map Prod.fst =
      some (xb a.xprev (4096 * pzSlot a.cur + k)) := by
    intro k hk
    have h1 : (bs[o + k]?).map Prod.fst = pg[k]? := by
      rw [← hys, List.getElem?_map, hys', List.getElem?_take, if_pos hk, List.getElem?_drop]
    have hxb : o + k < a.xprev.length := by
      have := Nat.mul_le_mul_right 4096 h3; omega
    rw [hcur, ← ho, h1, ← hpgx, ← ho, bytesAt_getElem? _ _ _ _ hk]
    exact (xb_some _ _ hxb).symm
  let a' : BAbs := ⟨C.setSlot (pzSlot C) pg, C.setSlot (pzSlot C) pg, a.xprev, a.xprev, .idle⟩
  have hok : bCsOk a' (csSynced m [] [] bs 0 0) := fun _ => by
    have h := bDur_sync_poison a hph m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using hD)
      (by simpa using hw)
    rw [hcur, hpgx] at h
    exact (bDur_idle_iff rfl).2 ((bDur_idle_iff rfl).1 h)
  have hcov' : ∀ b, b < m.size → m.dlo ≤ b → b < m.dhi →
      rMask R b = true ∨ ∃ x, bs[b]? = some x ∧ x = durB x.1 := by
    intro b hb _ _
    by_cases hL : o ≤ b ∧ b < o + 4096
    · left; exact rMask_true.2 ⟨(o, ys), List.mem_cons_self, by show o ≤ b ∧ b < o + ys.length; omega⟩
    · right
      have hb' : b < bs.length := by omega
      refine ⟨bs[b], List.getElem?_eq_getElem hb', ?_⟩
      refine hdur b bs[b] (List.getElem?_eq_getElem hb') fun r hr => ?_
      simp only [List.mem_singleton] at hr; subst hr; omega
  have hni : a.phase ≠ .init := by rw [hph]; intro h; cases h
  iapply (hSA fd dq d c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) a a' m bs (rMask R) hd (hns c hc) hcov' hok
    (bR_cur c.cg a a' (by show treeData (C.setSlot _ _) = _; rw [treeData_setSlot, hcur])
      (by show (C.setSlot _ _).txid = _; rw [setSlot_txid, hcur]) (by rw [hprev, hcur]) rfl hni
      (by intro h; cases h)))
    $$ [Hfd Hown HR]
  · iframe; iframe #
  inext
  iintro %e ⟨Hfd, Hr⟩
  iapply HΦ $$ %e
  iframe Hfd
  icases Hr with (⟨%he, Hown, HR⟩ | ⟨%he, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  isplitr
  · ipureintro; exact he
  iexists m.synced, ys.map (fun x => durB x.1)
  ihave HR := (ranges_mask p.ino (DFrac.own (1 : Qp).half) (bs.map (fun x => durB x.1)) (rDur R)
    (rDur_runs bs R hruns) (RDisj_rDur R hdisj)).2 $$ [HR]
  · have e : rMask (rDur R) = rMask R := by
      funext k
      simp [rMask, rDur, List.any_map, rIn, Function.comp_def]
    rw [e]; iexact HR
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc (C.setSlot (pzSlot C) pg) [] m.synced (bs.map (fun x => durB x.1)) a'
      ⟨rfl, rfl, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  isplitl [HR HG]
  · simp only [R, rDur, List.map_cons, List.map_nil]
    iapply (bBytes_os p o (DFrac.own 1) _).2
    rw [hdq]
    simp only [List.length_map]
    icases BigSepL.bigSepL_singleton.1 $$ HR with HR
    icases BigSepL.bigSepL_singleton.1 $$ HG with HG
    iframe
  ipureintro
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.map_map]; rfl

end res

end bbolt
end EtcdGrove
end Perennial
