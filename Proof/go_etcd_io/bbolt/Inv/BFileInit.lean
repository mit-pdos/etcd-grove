/-
bbolt's file while `Open` initializes it inside its crash invariant (B7, `notes/bbolt-durability-core.md`;
Lean-first, no Rocq counterpart). The crash invariant's phase `init` (`Crash/Dur.lean`'s `InitOk`):

* `initA`: the invariant's value through `init`, phase `init` at `init`'s committed state `initC` (its
  previous state the same, of the empty data: `bR`'s `BRInit`).
* `bFileI p c m bs`: the writer's whole share of the file `p` (in the crash invariant `c`) while `init`
  runs: the local caller's part at the value `initA` and the state `⟨m, bs⟩`, bbolt's half of every byte,
  the bytes' exclusivity tokens (authority and all fragments: `init` holds the whole file), and
  `FsNoErr` (crash mode).
* `bfile_alloc_init`: a file of `OsMeta` `m` and bytes `xs` into its crash invariant at phase `init`
  (`bfile_alloc_sy`'s, the history `{initC.txid ↦ ∅}` and the synced mark `initC.txid`), given the init
  facts of its state (`bCsOk initA`).
* `wp_bWriteAtI`: one of `init`'s writes (`os.File.WriteAt.specCrashILGR`: it may grow the file), the
  obligation from `bDur_write_init`; it lands whole (crash mode records `FsNoErr`), the new bytes' tokens
  allocated (`exMap_grow`).
* `wp_bFdatasyncI`: `init`'s first `fdatasync` (`syscall.Fdatasync.specCrashILR`, mask all the file),
  the file four pages (`bDur_sync_init`), the phase still `init`.
* `wp_bFdatasyncID`: `init`'s second `fdatasync`, the file `initImg`'s bytes
  (`syscall.Fdatasync.specCrashILAR`: the value moves to idle at `initC` as it lands, `bDur_init_done`;
  `bR` moves with it, `bR_same`), back to bbolt's idle shares `bMeta p initC [] m'` and `bBytes`.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.BFileCrash
public import Proof.go_etcd_io.bbolt.Inv.BFileTrunc
public import Proof.go_etcd_io.bbolt.Inv.BFileSync
public import Proof.go_etcd_io.bbolt.Open.InitImage
public import Spec.os.CrashStILG

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts]

/-- **The crash invariant's value through `init`** (see the file header). -/
def initA : BAbs := { cur := initC, prev := initC, xcur := initImg, xprev := initImg, phase := .init }

theorem initA_phase : initA.phase = .init := rfl

/-- `initA`'s client-resource facts' `init` clause. -/
theorem brInit_initA : BRInit initA := fun _ => ⟨rfl, initC_treeData⟩

/-- `init`'s end: idle at `initC`. -/
def initDoneA : BAbs := { cur := initC, prev := initC, xcur := initImg, xprev := initImg, phase := .idle }

end defs

section res
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The writer's whole share of the file while `init` runs** (see the file header). -/
def bFileI (p : BFile) (c : CsN) (m : OsMeta) (bs : List ByteG) : IProp GF :=
  iprop(csOwnIL (GF := GF) p.ino c.g c.ga ⟨m, bs, 0, 0, .idle⟩ initA ∗
    osBytes p.ino 0 (DFrac.own (1 : Qp).half) bs ∗
    ghostMapAuth (K := Nat) (V := Unit) c.ex 1 (exMap m.size) ∗
    ([∗list] k ∈ List.range' 0 m.size, ghostMapElem (K := Nat) (V := Unit) c.ex k (DFrac.own 1) ()) ∗
    ⌜FsNoErr⌝)

/-- **The file into its crash invariant at phase `init`** (see the file header). -/
theorem bfile_alloc_init (path : GoString) (i : Ino) (gc : GName) (N : Namespace) (m : OsMeta)
    (xs : List ByteG) (E : CoPset) (hl : xs.length = m.size) (hcut : m.cut = none)
    (hok : bCsOk initA ⟨m, xs, 0, 0, .idle⟩) (hne : FsNoErr) :
    ⊢ osMeta (GF := GF) i (DFrac.own 1) m -∗ osBytes i 0 (DFrac.own 1) xs -∗ ⧖ initC.txid ={E}=∗
      ∃ c : CsN, ⌜c.gc = gc ∧ c.N = N⌝ ∗
        bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗
        bFileI { path := path, ino := i, cs := some c } c m xs ∗
        ghostVar c.cg.cv (1 : Qp).half (treeData initC, initC.txid) ∗
        histE c.cg initC.txid (treeData initC) ∗ syncedE c.cg initC.txid := by
  iintro Hm Hb #Hrc
  have hwf : (⟨m, xs, 0, 0, .idle⟩ : CSt).Wf := ⟨hl, Nat.le_refl _, Nat.zero_le _, trivial⟩
  imod ghostVar_alloc (GF := GF) (treeData initC, initC.txid) with ⟨%γcv, Hcv⟩
  icases (ghostVar_split_half γcv 1 (treeData initC, initC.txid)).1 $$ Hcv with ⟨Hcv1, Hcv2⟩
  imod ghost_map_alloc (GF := GF) (∅ : GMap Nat Data) with ⟨%γhs, Hhs, -⟩
  imod ghost_map_insert_persist initC.txid (treeData initC) (by rfl) $$ Hhs with ⟨Hhs, #Hh⟩
  imod mono_nat_own_alloc (GF := GF) initC.txid with ⟨%γsy, Hsy, #Hsyl⟩
  let g : CsG := ⟨γcv, γhs, γsy⟩
  let H0 : GMap Nat Data := (∅ : GMap Nat Data).insert initC.txid (treeData initC)
  have hH0 : H0 !! initC.txid = some (treeData initC) := GMap.lookup_insert _ _ _
  have hval : bRFacts H0 initC.txid initA := by
    refine ⟨hH0, hH0, ?_, Nat.le_refl _, .inr rfl, brInit_initA⟩
    intro k d hk
    show k ≤ initC.txid
    by_cases hkc : k = initC.txid
    · omega
    · have hk' : H0 !! k = some d := hk
      simp only [H0] at hk'
      rw [GMap.lookup_insert_ne _ _ (Ne.symm hkc)] at hk'
      cases hk'
  ihave HR : bR (GF := GF) g initA $$ [Hcv1 Hhs Hsy]
  · unfold bR
    dsimp only [initA]
    iframe Hcv1 Hrc
    iexists H0, initC.txid
    iframe
    ipureintro; exact hval
  imod csInvIR_alloc_c (bR g) N i gc bCsOk ⟨m, xs, 0, 0, .idle⟩ initA E rfl
    (Nat.le_refl _) hwf hcut hok $$ Hm Hb HR with ⟨%γ, %γa, #Hinv, Hown⟩
  icases (csOwnI_split i γ γa ⟨m, xs, 0, 0, .idle⟩ initA rfl rfl rfl).1 $$ Hown with ⟨Hown, Hb⟩
  imod ghost_map_alloc (GF := GF) (exMap m.size) with ⟨%γe, Hauth, Hfr⟩
  ihave Hfr := exMap_frags γe m.size $$ Hfr
  imodintro
  iexists ⟨γ, γa, gc, N, γe, g⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitr
  · unfold bCsInv; iexact Hinv
  isplitl [Hown Hb Hauth Hfr]
  · unfold bFileI; dsimp only
    iframe Hown Hb Hauth Hfr
    ipureintro; exact hne
  iframe Hcv2
  isplitr
  · unfold histE; iexact Hh
  unfold syncedE; iexact Hsyl

omit go_gctx sem in
theorem range'_join (a b : Nat) (h : a ≤ b) :
    List.range' 0 a ++ List.range' a (b - a) = List.range' 0 b := by
  have e : List.range' 0 a ++ List.range' (0 + a) (b - a) = List.range' 0 (a + (b - a)) :=
    List.range'_append_1
  rw [Nat.zero_add, show a + (b - a) = b by omega] at e
  exact e

variable [os.Assumptions] in
/-- **One of `init`'s writes, in crash mode** (see the file header). -/
theorem wp_bWriteAtI (hWG : os.File.WriteAt.specCrashILGR (GF := GF) (hG := hG))
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (data : List w8)
    (dqs : DFrac) (off : w64) (dq : DFrac) (d : OsFd) (p : BFile) (c : CsN) (hc : p.cs = some c)
    (m : OsMeta) (bs : List ByteG) (hd : d.ino = p.ino) (hwr : d.writable = true)
    (h0 : 0 ≤ off.toInt) (hoff : off.toNat ≤ m.size) (hend : off.toNat + data.length ≤ 16384)
    (hpos : 0 < data.length) (hmaps : m.maps = ∅)
    (hdata : ∀ b, off.toNat ≤ b →
      data.getD (b - off.toNat) 0 = 0 ∨ data.getD (b - off.toNat) 0 = initByte b)
    (hD : InitData ⟨m, bs, 0, 0, .idle⟩ off.toNat data)
    (hns : bNsOk p) :
    {{ osInv (GF := GF) ∗ bCsInv p ∗ os.ownFile (GF := GF) f fd name dqf ∗ sl ↦*{dqs} data ∗
        osFd (GF := GF) fd dq d ∗ bFileI p c m bs }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteAt")) (Val #sl))
        (Val #off))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
        ⌜n = W64 data.length ∧ err = interface.nil⌝ ∗
        ∃ (m' : OsMeta) (bs' : List ByteG), bFileI p c m' bs' ∗
          ⌜m'.maps = ∅ ∧ m'.size = max m.size (off.toNat + data.length) ∧ bs'.length = m'.size ∧
            (∀ i < data.length, (bs'[off.toNat + i]?).map Prod.fst = data[i]?) ∧
            (∀ b, (b < off.toNat ∨ off.toNat + data.length ≤ b) → bs'[b]? = bs[b]?)⌝ }} := by
  iintro %Φ ⟨#Hos, #Hinv, Hf, Hsl, Hfd, Hm⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  iunfold bFileI at Hm
  icases Hm with ⟨Hown, Hb, Ha, Hg, %hfs⟩
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ initA ⊤
    CoPset.subseteq_top $$ Hci Hown with ⟨Hown, %Hok⟩
  have hDur : BDur initA ⟨m, bs, 0, 0, .idle⟩ := Hok.1 hfs
  have hbl : bs.length = m.size := hDur.1.1
  have hobl := bDur_write_init initA rfl m bs 0 0 off.toNat data hDur hoff hend hdata hD
  -- the exclusivity tokens of the bytes the write may add
  imod exMap_grow c.ex m.size (max m.size (off.toNat + data.length) - m.size) $$ Ha with ⟨Ha, Hg2⟩
  rw [show m.size + (max m.size (off.toNat + data.length) - m.size) =
    max m.size (off.toNat + data.length) by omega]
  ihave Hg : ([∗list] k ∈ List.range' 0 m.size ++
      List.range' m.size (max m.size (off.toNat + data.length) - m.size),
      ghostMapElem (K := Nat) (V := Unit) c.ex k (DFrac.own 1) ()) $$ [Hg Hg2]
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hg]
    · iexact Hg
    iexact Hg2
  rw [range'_join m.size (max m.size (off.toNat + data.length)) (by omega)]
  iapply (hWG f fd name dqf sl data dqs off dq d c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) initA m bs hd
    hwr h0 hoff (by unfold maxBytes; omega) (by omega) hpos (by omega) (hns c hc)
    (fun nn m' bs' hR => ⟨fun _ => (hobl nn m' bs' hR).1,
      fun hl t n hfr _ => (hobl nn m' bs' hR).2 hl t n hfr⟩)) $$ [Hf Hsl Hfd Hown Hb]
  · iframe; iframe #
    rw [hmaps]; unfold mcellsAny; iapply BigSepM.bigSepM_empty.2; iempintro
  inext
  iintro %n %err ⟨Hf, Hsl, Hfd, -, %nn, %m', %bs', %Hr, Hown, Hb⟩
  obtain ⟨hR, hres⟩ := Hr
  rcases hres with ⟨hn, herr, hnn, hsz, hvals⟩ | ⟨-, -, hne⟩
  rotate_left
  · exact absurd hfs hne
  obtain ⟨hW, -, -⟩ := hR.wIn hbl hoff
  have hs1 := hW.sz1
  have hs2 := hW.sz2
  simp only [wT] at hs2
  have hm' : m'.size = max m.size (off.toNat + data.length) := by omega
  rw [← hm']
  iapply HΦ $$ %n %err
  iframe Hf Hsl Hfd
  isplitr
  · ipureintro; exact ⟨hn, herr⟩
  iexists m', bs'
  isplitl [Hown Hb Ha Hg]
  · unfold bFileI
    iframe Hown Hb Ha Hg
    ipureintro; exact hfs
  ipureintro
  exact ⟨by rw [hW.maps]; exact hmaps, rfl, hW.len, hvals, hW.out⟩

variable [syscall.Assumptions] in
/-- **`init`'s first `fdatasync`, in crash mode** (see the file header). -/
theorem wp_bFdatasyncI (hSC : syscall.Fdatasync.specCrashILR (GF := GF) (hG := hG))
    (fd : w64) (dq : DFrac) (d : OsFd) (p : BFile) (c : CsN) (hc : p.cs = some c) (m : OsMeta)
    (bs : List ByteG) (hd : d.ino = p.ino) (hns : bNsOk p) (hsz : m.size = 16384)
    (hpg : ∀ b, 8192 ≤ b → b < 16384 → (bs[b]?).map Prod.fst = some (initByte b)) :
    {{ osInv (GF := GF) ∗ bCsInv p ∗ osFd (GF := GF) fd dq d ∗ bFileI p c m bs }}
      (App (Val (@! syscall.Fdatasync)) (Val #fd))
    {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗ ⌜e = 0⌝ ∗
        bFileI p c m.synced (bs.map (fun x => durB x.1)) }} := by
  iintro %Φ ⟨#Hos, #Hinv, Hfd, Hm⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  iunfold bFileI at Hm
  icases Hm with ⟨Hown, Hb, Ha, Hg, %hfs⟩
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ initA ⊤
    CoPset.subseteq_top $$ Hci Hown with ⟨Hown, %Hok⟩
  have hok : bCsOk initA (csSynced m [] [] bs 0 0) := fun hf =>
    bDur_sync_init initA rfl m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using Hok.1 hf) hsz
      (by simpa using hpg)
  ihave Hb := (cBytes_full p.ino (fun _ => DFrac.own (1 : Qp).half) (fun _ => true)
    (DFrac.own (1 : Qp).half) 0 bs (fun _ _ => ⟨rfl, rfl⟩)).2 $$ Hb
  iapply (hSC fd dq d c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) initA m bs (fun _ => true) hd (hns c hc)
    (fun _ _ _ _ => .inl rfl) hok) $$ [Hfd Hown Hb]
  · iframe; iframe #
  inext
  iintro %e ⟨Hfd, Hr⟩
  icases Hr with (⟨%he, Hown, Hb⟩ | ⟨%he, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  ihave Hb := (cBytes_full p.ino (fun _ => DFrac.own (1 : Qp).half) (fun _ => true)
    (DFrac.own (1 : Qp).half) 0 (bs.map (fun x => durB x.1)) (fun _ _ => ⟨rfl, rfl⟩)).1 $$ Hb
  iapply HΦ $$ %e
  iframe Hfd
  isplitr
  · ipureintro; exact he
  unfold bFileI
  have hcs : csSynced m [] [] bs 0 0 = ⟨m.synced, bs.map (fun x => durB x.1), 0, 0, .idle⟩ := by
    simp [csSynced]
  rw [hcs, show m.synced.size = m.size from rfl]
  iframe Hown Hb Ha Hg
  ipureintro; exact hfs

variable [syscall.Assumptions] in
/-- **`init`'s second `fdatasync`, in crash mode** (see the file header): the file `initImg`'s bytes in
the page cache; the value moves to idle at `initC`, and bbolt's shares are the idle ones. -/
theorem wp_bFdatasyncID (hSA : syscall.Fdatasync.specCrashILAR (GF := GF) (hG := hG))
    (fd : w64) (dq : DFrac) (d : OsFd) (p : BFile) (c : CsN) (hc : p.cs = some c) (m : OsMeta)
    (bs : List ByteG) (hd : d.ino = p.ino) (hns : bNsOk p) (hsz : m.size = 16384)
    (himg : ∀ b < 16384, (bs[b]?).map Prod.fst = some (initByte b)) :
    {{ osInv (GF := GF) ∗ bCsInv p ∗ osFd (GF := GF) fd dq d ∗ bFileI p c m bs }}
      (App (Val (@! syscall.Fdatasync)) (Val #fd))
    {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗ ⌜e = 0⌝ ∗
        bMeta p initC [] m.synced ∗ bBytes p 0 (DFrac.own 1) (bs.map (fun x => durB x.1)) }} := by
  iintro %Φ ⟨#Hos, #Hinv, Hfd, Hm⟩ HΦ
  ihave #Hci := bCsInv_some p c hc $$ Hinv
  iunfold bFileI at Hm
  icases Hm with ⟨Hown, Hb, Ha, Hg, %hfs⟩
  imod csOwnILR_ok (bR c.cg) c.N p.ino c.g c.ga c.gc bCsOk ⟨m, bs, 0, 0, .idle⟩ initA ⊤
    CoPset.subseteq_top $$ Hci Hown with ⟨Hown, %Hok⟩
  have hbl : bs.length = m.size := (Hok.1 hfs).1.1
  have hok : bCsOk initDoneA (csSynced m [] [] bs 0 0) := fun hf =>
    bDur_init_done initA rfl m [] [] bs 0 0 (fun y hy => by cases hy) (by simpa using Hok.1 hf) hsz
      (by simpa using himg)
  have hRR : bR (GF := GF) c.cg initA ⊣⊢ bR c.cg initDoneA :=
    ⟨bR_same c.cg initA initDoneA rfl rfl (BRInit.of_ne (by intro h; cases h)),
      bR_same c.cg initDoneA initA rfl rfl brInit_initA⟩
  ihave Hb := (cBytes_full p.ino (fun _ => DFrac.own (1 : Qp).half) (fun _ => true)
    (DFrac.own (1 : Qp).half) 0 bs (fun _ _ => ⟨rfl, rfl⟩)).2 $$ Hb
  iapply (hSA fd dq d c.N p.ino c.g c.ga c.gc bCsOk (bR c.cg) initA initDoneA m bs (fun _ => true) hd
    (hns c hc) (fun _ _ _ _ => .inl rfl) hok hRR) $$ [Hfd Hown Hb]
  · iframe; iframe #
  inext
  iintro %e ⟨Hfd, Hr⟩
  icases Hr with (⟨%he, Hown, Hb⟩ | ⟨%he, -, -⟩)
  rotate_left
  · exact absurd hfs he.2
  ihave Hb := (cBytes_full p.ino (fun _ => DFrac.own (1 : Qp).half) (fun _ => true)
    (DFrac.own (1 : Qp).half) 0 (bs.map (fun x => durB x.1)) (fun _ _ => ⟨rfl, rfl⟩)).1 $$ Hb
  have hcs : csSynced m [] [] bs 0 0 = ⟨m.synced, bs.map (fun x => durB x.1), 0, 0, .idle⟩ := by
    simp [csSynced]
  rw [hcs]
  have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
  iapply HΦ $$ %e
  iframe Hfd
  isplitr
  · ipureintro; exact he
  isplitl [Hown Ha]
  · iapply bMeta_of_own p c hc initC [] m.synced (bs.map (fun x => durB x.1)) initDoneA
      ⟨rfl, rfl, fun k x hk _ => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk); rfl, hfs, xsOne_synced m⟩
      $$ [Hown Ha]
    iframe
  iapply (bBytes_os p 0 (DFrac.own 1) _).2
  rw [hdq]
  iframe Hb
  unfold bGhost; rw [hc]; dsimp only
  simp only [List.length_map]
  rw [hbl]
  iexact Hg

end res

end bbolt
end EtcdGrove
end Perennial
