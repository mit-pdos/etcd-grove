/- Lean-first (no Rocq counterpart).

# The tail's `pwrite` end with no errno (`NoIoErr`, `notes/wal-units/noioerr.md`)

`wp_tailPWriteFinishWNE`: `wp_tailPWriteFinishW` (`TailWriterW.lean`) over a semantics whose steps satisfy
the premise **no I/O error on chosen files** (every inode covered), at an offset below `maxBytes`: the
same proof with `wp_osPWriteFinishKNE` in place of `wp_osPWriteFinishK`, the errno 0. Under `NoFileMax`
(`FsStepSat (NoFileMax Sio)`, the semantics with the stall, `notes/wal-hdl-room.md`) at any offset: a write
at or past `maxBytes` only stalls (`wp_ext_postS` with no value outcome). The first brick of
an error-free tail writer (the rest: `notes/wal-units/noioerr.md`, "What is left").
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailWriterW
public import GooseLang.Ext.Fs.NoIoErrSpecs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)]

/-- **`wp_tailPWriteFinishW` with no errno** (`NoIoErr`, every inode covered; the write's offset below
`maxBytes`, or `NoFileMax`, where a write at or past it only stalls): as `wp_tailPWriteFinishW`, the `k`
bytes written (`wp_osPWriteFinishK true`), the write position past them (or where it was), the file idle;
the size `pwSize` (below `maxBytes` if it grew: `PwCut`); the program's tail facts `TailMetaL`, and
`TailMetaW` after a write of all of its data up to `E`; the write's range carries its candidate on every
byte the file has after it. -/
theorem wp_tailPWriteFinishWNE (hS0 : ∀ st i, Sio.ino st i) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (dir : GoString)
    (γ : GName) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (wr : Nat) (i : Ino)
    (fl : SegFl) (E : Nat) (Φ : val → IProp GF) (hrz : fl.rz = none) (hn : 0 < fl.n)
    (hm : TailMetaL fl.m fl.bs E) (hoffl : fl.off ≤ fl.m.size) (hwrf : fl.off ≤ wr)
    (hE : fl.off + fl.data.length ≤ E) (hoffM : fl.off < maxBytes ∨ Nonempty (FsStepSat (NoFileMax Sio)))
    (hS : fl.data <+: (tailStream Mr H md cuts).drop fl.off) :
    ⊢ walAreaOk walCodec Mr R jr r -∗
      walTailFlW dir γ (H, md, cuts, wr, i, some fl) i fl -∗
      (∀ (k : Nat) (zs : List Cands),
        ⌜k ≤ fl.data.length ∧ (k = fl.data.length ∨ 0 < k) ∧
          (k = 0 ∨ fl.off + k ≤ maxBytes) ∧
          TailMetaL (pwPostK true fl.m fl.off fl.data k fl.n)
            (finBytes fl.m fl.bs fl.off fl.data k fl.n zs) E ∧
          (k = fl.data.length → fl.off + fl.data.length = E →
            TailMetaW (pwPostK true fl.m fl.off fl.data k fl.n)
              (finBytes fl.m fl.bs fl.off fl.data k fl.n zs)) ∧
          (pwPostK true fl.m fl.off fl.data k fl.n).size = pwSize fl.m.size fl.off k ∧
          (∀ b, fl.off ≤ b → b < fl.off + fl.data.length → b < pwSize fl.m.size fl.off k →
            (fl.data.getD (b - fl.off) 0, fl.n) ∈
              ((finBytes fl.m fl.bs fl.off fl.data k fl.n zs).getD b (0, [])).2)⌝ -∗
        walTailKey (W := W) dir γ -∗
        tailVar (W := W) γ ((H, md, cuts, max wr (fl.off + k), i, none) : TailG) -∗
        osMeta i (DFrac.own (1 : Qp).half) (pwPostK true fl.m fl.off fl.data k fl.n) -∗
        osBytes i 0 (DFrac.own (1 : Qp).half) (finBytes fl.m fl.bs fl.off fl.data k fl.n zs) -∗
        Φ (PairV (#(W64 k)) (#(0 : w64)))) -∗
      WP (ExternalOp fsExt.name "PWriteFinish" (Val (osTokV fl.t))) {{ Φ }} := by
  iintro #Harea Hfl HΦ
  unfold walTailFlW
  icases Hfl with ⟨Hk, Hv, Hp1, Hs1⟩
  ihave #HareaC := Harea
  iunfold walAreaOk at Harea
  icases Harea with ⟨#Hinv, #Hos, -⟩
  -- the peek: the invariant opened, the token lent, the invariant closed unchanged
  ihave #Hpeek : □ (iprop(walTailKey (W := W) dir γ ∗
      tailVar (W := W) γ ((H, md, cuts, wr, i, some fl) : TailG)) -∗
      notCrashed (GF := GF) -∗ |={⊤, (⊤ : CoPset) \ ↑walN}=> notCrashed (GF := GF) ∗
        pwTok fl.t i fl.off fl.data fl.m (cfRange fl.m fl.bs fl.off fl.data.length) fl.n ∗
        (pwTok fl.t i fl.off fl.data fl.m (cfRange fl.m fl.bs fl.off fl.data.length) fl.n ={(⊤ : CoPset) \ ↑walN, ⊤}=∗
          walTailKey (W := W) dir γ ∗ tailVar (W := W) γ ((H, md, cuts, wr, i, some fl) : TailG))) $$ []
  · imodintro
    iintro ⟨Hk, Hv⟩ Hnc
    imod walInv_open walCodec Mr R jr r ⊤ CoPset.subseteq_top $$ Hinv Hnc with ⟨⟨%s, Hb⟩, Hnc, Hcl⟩
    ihave Hk := (show walTailKey (W := W) dir γ ⊢ walTailKeyLB (W := W) dir γ none false by
      rw [walTailKeyLB_none]) $$ Hk
    icases walInvBody_tailW walCodec Mr R jr r s dir γ none false _ fl.m $$ Hb Hk Hv [] with
      ⟨%Ls, %cl, %nn, %F, %dw, %lay, %pre, %g0, %hp, Hseg, Hk, Hv, Hv', -, Hclose⟩
    · dsimp only [tailHeld]; iempintro
    ihave Hk := (show walTailKeyLB (W := W) dir γ none false ⊢ walTailKey (W := W) dir γ by
      rw [walTailKeyLB_none]) $$ Hk
    obtain ⟨-, hl, hs, htg0, hW, -⟩ := hp
    have htg := htg0
    simp only [tailG, Prod.mk.injEq] at htg
    obtain ⟨-, -, -, -, hino, hF⟩ := htg
    rw [segResF_flW F g0 fl hF hrz]
    icases Hseg with ⟨Htok, Hrest⟩
    subst hino
    imodintro
    iframe Hnc Htok
    iintro Htok
    have hp := walsOk_self (g := g0) hW hl hs
    ihave Hv' : tailVar (W := W) γ (tailG dw lay g0.ino (F !! g0.ino)) $$ [Hv']
    · rw [← htg0]; iexact Hv'
    ihave Hb := Hclose $$ %g0 %lay.wr %F [] [Htok Hrest] [Hv']
    · ipureintro; exact ⟨rfl, rfl, fun _ _ => rfl, Or.inl rfl, hp.1, hp.2, trivial, ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
    · rw [segResF_flW F g0 fl hF hrz]; iframe
    · rw [tailLay_self hs]; iexact Hv'
    imod Hcl $$ [Hb]
    · iexists s; iexact Hb
    imodintro
    iframe
  by_cases hoffL : fl.off < maxBytes
  case neg =>
    -- at or past `maxBytes`: under `NoFileMax` every step of the call is the stall
    obtain ⟨hsatM⟩ := hoffM.resolve_left hoffL
    iapply wp_ext_postS "PWriteFinish" (osTokV fl.t) (by simp [val.isPanic])
      (pwTok fl.t i fl.off fl.data fl.m (cfRange fl.m fl.bs fl.off fl.data.length) fl.n)
      (fun (st : OsState) => ∃ c, st.proc.inflight !! fl.t = some c ∧ c.kind = .write fl.off fl.data)
      (pwTok_inflight fl.t i fl.off fl.data fl.m (cfRange fl.m fl.bs fl.off fl.data.length) fl.n)
      (fun _ => False) stallLoop
      (fun h st g e' h' st' g' ⟨c, hc, hk⟩ hs => Or.inr
        ((hsatM.sat_or_self _ _ _ _ _ _ _ _ _ hs).resolve_left (fun hq => by
          have := (hq (by simp only [IoCovers]; exact ⟨fl.t, c, rfl, hc, hS0 _ _⟩) fl.t c rfl hc).1 rfl
            fl.off fl.data hk
          omega)).2.1)
      Φ (wp_stallLoop _) _ _ $$ [Hk Hv]
    · iapply Hpeek $$ [Hk Hv]
      iframe
    iintro ⟨Hk, Hv⟩
    iapply wp_tailPWriteFinishW Mr R jr r dir γ H md cuts wr i fl E _ hrz hn hm hoffl hwrf hE hS
      $$ HareaC [Hk Hv Hp1 Hs1]
    · unfold walTailFlW; iframe
    iintro %k %e %zs %hk Hk Hv Hm Hb %hf
    exact hf.elim
  iapply wp_osPWriteFinishKNE hS0 true fl.t i fl.off fl.data fl.m (cfRange fl.m fl.bs fl.off fl.data.length)
    fl.n hoffL osN_sub_nwal (iprop(walTailKey (W := W) dir γ ∗
      tailVar (W := W) γ ((H, md, cuts, wr, i, some fl) : TailG))) _ $$ Hos [Hk Hv] Hpeek
  · iframe
  iintro ⟨Hk, Hv⟩ Hnc
  imod walInv_open walCodec Mr R jr r ⊤ CoPset.subseteq_top $$ Hinv Hnc with ⟨⟨%s, Hb⟩, Hnc, Hcl⟩
  ihave Hk := (show walTailKey (W := W) dir γ ⊢ walTailKeyLB (W := W) dir γ none false by
    rw [walTailKeyLB_none]) $$ Hk
  icases walInvBody_tailW walCodec Mr R jr r s dir γ none false _ fl.m $$ Hb Hk Hv [] with
    ⟨%Ls, %cl, %nn, %F, %dw, %lay, %pre, %g0, %hp, Hseg, Hk, Hv, Hv', -, Hclose⟩
  · dsimp only [tailHeld]; iempintro
  ihave Hk := (show walTailKeyLB (W := W) dir γ none false ⊢ walTailKey (W := W) dir γ by
    rw [walTailKeyLB_none]) $$ Hk
  obtain ⟨hdw, hl, hs, htg0, hW, ⟨ents, habs⟩, hcut0, hZ, hB, -⟩ := hp
  have htg := htg0
  simp only [tailG, Prod.mk.injEq] at htg
  obtain ⟨hH, hmd, hcuts, hwrl, hino, hF⟩ := htg
  rw [segResF_flW F g0 fl hF hrz]
  icases Hseg with ⟨Htok, Hp2, Hs2, %hok⟩
  have hok' := hok
  obtain ⟨-, hd, hl', hmc, hom, -, -⟩ := hok'
  subst hino
  icases pwTok_facts _ _ _ _ _ _ _ $$ Htok with ⟨Htok, %hgap⟩
  obtain ⟨hgap, -, -⟩ := hgap
  have hlo : cfLo fl.m fl.off = fl.off := by unfold cfLo; omega
  have hrl : (cfRange fl.m fl.bs fl.off fl.data.length).length =
      min (fl.off + fl.data.length) fl.m.size - fl.off := by
    unfold cfRange; rw [hlo]; simp only [List.length_take, List.length_drop, cfHi]; omega
  imodintro
  iframe Hnc Htok
  isplit
  · -- the stall: the invariant closed again, unchanged
    iintro Htok
    have hp := walsOk_self (g := g0) hW hl hs
    ihave Hv' : tailVar (W := W) γ (tailG dw lay g0.ino (F !! g0.ino)) $$ [Hv']
    · rw [← htg0]; iexact Hv'
    ihave Hb := Hclose $$ %g0 %lay.wr %F [] [Htok Hp2 Hs2] [Hv']
    · ipureintro; exact ⟨rfl, rfl, fun _ _ => rfl, Or.inl rfl, hp.1, hp.2, trivial, ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
    · rw [segResF_flW F g0 fl hF hrz]; iframe; ipureintro; exact hok
    · rw [tailLay_self hs]; iexact Hv'
    imod Hcl $$ [Hb]
    · iexists s; iexact Hb
    imodintro
    ipureintro; trivial
  iintro %k %e %zs %hke %hzc %hcut Hm Hrg -
  obtain ⟨hk, hke2, hzl, -⟩ := hke
  have hdl : 0 < fl.data.length := List.length_pos_iff.2 hd
  have hps := pwSize_ge_off (k := k) hoffl
  have hps2 := pwSize_le_max' (sz := fl.m.size) (off := fl.off) hk
  icases (osMeta_halves _ _).1 $$ Hm with ⟨Hm1, Hm2⟩
  icases (osBytes_halves _ _ _).1 $$ Hrg with ⟨Hr1, Hr2⟩
  have hl1 : 0 + (fl.bs.take (cfLo fl.m fl.off)).length = fl.off := by
    simp only [List.length_take]; rw [hlo]; omega
  have hl2 : fl.off + (pwBytes fl.m.size fl.off fl.data k fl.n
      (cfRange fl.m fl.bs fl.off fl.data.length) zs).length =
      cfHi fl.m fl.off fl.data.length ∨ fl.bs.drop (cfHi fl.m fl.off fl.data.length) = [] := by
    by_cases hin : fl.off + fl.data.length ≤ fl.m.size
    · left; rw [pwBytes_length]; unfold cfHi; unfold pwSize; split <;> omega
    · right; apply List.drop_eq_nil_of_le; unfold cfHi; omega
  ihave Hb1 := osBytes_join3 g0.ino 0 fl.off (cfHi fl.m fl.off fl.data.length) _ _ _ _ hl1 hl2
    $$ [Hp1 Hr1 Hs1]
  · iframe
  ihave Hb2 := osBytes_join3 g0.ino 0 fl.off (cfHi fl.m fl.off fl.data.length) _ _ _ _ hl1 hl2
    $$ [Hp2 Hr2 Hs2]
  · iframe
  have hfb : ∀ dq, (osBytes g0.ino 0 dq (fl.bs.take (cfLo fl.m fl.off) ++
      pwBytes fl.m.size fl.off fl.data k fl.n (cfRange fl.m fl.bs fl.off fl.data.length) zs ++
      fl.bs.drop (cfHi fl.m fl.off fl.data.length)) : IProp GF) ⊢
      osBytes g0.ino 0 dq (finBytes fl.m fl.bs fl.off fl.data k fl.n zs) := fun _ => by
    unfold finBytes; exact .rfl
  ihave Hb1 := hfb _ $$ Hb1
  ihave Hb2 := hfb _ $$ Hb2
  let g' := segFinW fl g0 k zs
  let F' : GMap Ino SegFl := GMap.delete g0.ino F
  imod tailVar_update γ _ _ (tailG dw (tailLay lay pre g' (max lay.wr (fl.off + k))) g'.ino
    (F' !! g'.ino)) $$ Hv Hv' with ⟨Hv, Hv'⟩
  have hpre' : fl.data <+: (segStream walCodec Mr dw lay.cuts lay.cuts.length).drop fl.off := by
    rw [← hcuts]; rw [hH, hmd] at hS; exact hS
  have hmL := hm.fin (n := fl.n) (zs := zs) hoffl hdl hE hk
  have habs' : ∀ ents', WalAbsD walCodec Mr dw lay ents' →
      WalAbsD walCodec Mr dw (tailLay lay pre g' (max lay.wr (fl.off + k))) ents' := fun ents' h =>
    walAbsD_finishW h hs hok (by omega) hk hn hpre' hzl hzc
  have hgl0 : g0.bs.length = fl.m.size := by
    have := (habs.metas g0 (by rw [hs]; simp)).1
    rw [← this, hom, wrMeta_size]
  have hzf0 : ∀ z, g0.om.zf = some z → g0.bs.length ≤ z := fun z hz => by
    have := hmL.1.2.2.1.ge z (by rw [hom] at hz; exact hz)
    rw [pwPostK_size] at this; omega
  have hzf' : ∀ z, g'.om.zf = some z → g'.bs.length ≤ z := fun z hz => by
    rw [show g'.bs.length = (pwPostK true fl.m fl.off fl.data k fl.n).size from hmL.1.1]
    exact hmL.1.2.2.1.ge z hz
  have hstep : TailCrashStepF walCodec Mr dw lay pre g0 g' (max lay.wr (fl.off + k)) cl nn := by
    intro e0 hF hndF
    have hF' := walAbsD_full_tail habs hF (habs' ents habs) hs rfl rfl hndF rfl rfl (Nat.le_refl _)
    rw [← tailLay_unpurge] at hF'
    exact tailCrashStep_any walCodec_ok hF hF' hZ hB hndF (by simp [hs]) rfl hzf0 hzf'
  ihave Hb := Hclose $$ %g' %(max lay.wr (fl.off + k)) %F' [] [Hm2 Hb2] Hv'
  · ipureintro
    exact ⟨rfl, rfl, fun i' hi => GMap.lookup_delete_ne _ (Ne.symm hi), Or.inr hZ,
      walsOk_tailA hW hdw hl hs rfl rfl (by simp only [g', segFinW]; rw [pwPostK_cut]; exact hmc) habs' hstep,
      fun K c h => dirKeysOk_tailA hW hdw hl hstep h, trivial, ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
  · unfold segResF
    rw [show F' !! g'.ino = none from GMap.lookup_delete_eq _ _]
    dsimp only
    unfold segRes
    dsimp only [g', segFinW]
    iframe Hm2 Hb2
  imod Hcl $$ [Hb]
  · iexists s; iexact Hb
  imodintro
  iintro %he0
  subst he0
  have hke2 : k = fl.data.length ∨ 0 < k := by
    rcases hke2 with ⟨h1, -⟩ | h1
    · exact h1
    · exact absurd rfl h1
  have hpost : k ≤ fl.data.length ∧ (k = fl.data.length ∨ 0 < k) ∧
      (k = 0 ∨ fl.off + k ≤ maxBytes) ∧
      TailMetaL (pwPostK true fl.m fl.off fl.data k fl.n)
        (finBytes fl.m fl.bs fl.off fl.data k fl.n zs) E ∧
      (k = fl.data.length → fl.off + fl.data.length = E →
        TailMetaW (pwPostK true fl.m fl.off fl.data k fl.n)
          (finBytes fl.m fl.bs fl.off fl.data k fl.n zs)) ∧
      (pwPostK true fl.m fl.off fl.data k fl.n).size = pwSize fl.m.size fl.off k ∧
      (∀ b, fl.off ≤ b → b < fl.off + fl.data.length → b < pwSize fl.m.size fl.off k →
        (fl.data.getD (b - fl.off) 0, fl.n) ∈
          ((finBytes fl.m fl.bs fl.off fl.data k fl.n zs).getD b (0, [])).2) :=
    ⟨hk, hke2, hcut.2, hmL.1, hmL.2, pwPostK_size _ _ _ _ _,
      fun b h1 h2 h3 => segFinW_candW (zs := zs) hok hk b h1 h2 h3⟩
  have htv : tailG dw (tailLay lay pre g' (max lay.wr (fl.off + k))) g'.ino (F' !! g'.ino) =
      ((H, md, cuts, max wr (fl.off + k), g0.ino, none) : TailG) := by
    rw [show F' !! g'.ino = none from GMap.lookup_delete_eq _ _]
    simp only [tailG, tailLay, g', segFinW]
    rw [hH, hmd, hcuts, hwrl]
  rw [htv]
  iapply HΦ $$ %k %zs %hpost Hk Hv Hm1
  iexact Hb1

/-- **`wp_tailWriteW` with no error** (`NoIoErr`, every inode covered; the write's end at most
`maxBytes`, so that every attempt starts below it, or `NoFileMax`, where an attempt at or past it only
stalls): the same loop over `wp_tailPWriteFinishWNE`, every
attempt's errno 0 (no `EINTR`, no error exit): only the success arm. -/
theorem wp_tailWriteWNE (hS0 : ∀ st i, Sio.ino st i) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (r : GoString) (dir : GoString) (γ : GName) (H : List (WalOpG WalEnt)) (md : List w8)
    (cuts : List Nat) (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (data : List w8) (dqs : DFrac) (o : w64) (wr : Nat) (dq : DFrac) (d : OsFd) (m : OsMeta)
    (bs : List ByteG) (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (h0 : 0 ≤ o.toInt)
    (hwrn : o.toNat = wr) (hn : 0 < data.length) (hin : wr ≤ m.size)
    (hmax : o.toInt + data.length < 2 ^ 62)
    (hS : data <+: (tailStream Mr H md cuts).drop wr) (hm : TailMetaW m bs) (hlw : LoWr m wr)
    (hmaxb : wr + data.length ≤ maxBytes ∨ Nonempty (FsStepSat (NoFileMax Sio))) :
    {{ walAreaOk walCodec Mr R jr r ∗ os.ownFile f fd name dqf ∗ os.ownOff f o ∗
        sl ↦*{dqs} data ∗ osFd fd dq d ∗ walTailKey (W := W) dir γ ∗
        tailVar (W := W) γ ((H, md, cuts, wr, d.ino, none) : TailG) ∗
        osMeta d.ino (DFrac.own (1 : Qp).half) m ∗ osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗
        (⌜err = interface.nil ∧ n = W64 data.length⌝ ∗ os.ownOff f (o + W64 data.length) ∗
            osFd fd dq d ∗ walTailKey (W := W) dir γ ∗
            tailVar (W := W) γ ((H, md, cuts, wr + data.length, d.ino, none) : TailG) ∗
            ∃ (m' : OsMeta) (bs' : List ByteG), osMeta d.ino (DFrac.own (1 : Qp).half) m' ∗
              osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs' ∗ ⌜TailMetaW m' bs' ∧
                m'.size = max m.size (wr + data.length) ∧
                wr + data.length ≤ max m.size maxBytes ∧ LoWr m' (wr + data.length)⌝) }} := by
  subst hwrn
  unfold os.ownOff
  wp_start as ⟨#Harea, Hf, ⟨%inner, #Hfi, Ho⟩, Hsl, Hosfd, Hk, Hv, Hm, Hb⟩
  ihave #Hf2 := Hfi
  iStructNamed Hf2
  icases ownSlice_len sl dqs data $$ Hsl with %Hlen
  icases ownSlice_wf sl dqs data $$ Hsl with %Hwfs
  iunfold os.ownFile at Hf
  icases Hf with ⟨%inner0, #Hf0, Hfd, #Hn, #Hn0b, #Hap0, #Hsys⟩
  icombine Hfi Hf0 gives %hin0
  cases hin0
  try wp_auto
  have hsl0 : sl.len = W64 data.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2; word
  rw [decide_eq_false (show ¬ sint.Z fd < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd)]
  try wp_auto
  rw [decide_eq_false (show ¬ sl.len = W64 0 by
    rw [hsl0]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofInt] at this; omega)]
  try wp_auto
  rw [decide_eq_false (show ¬ sint.Z o < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; simp only [sint.Z]; omega)]
  try wp_auto
  have hsum : sint.Z (o + sl.len) = o.toInt + data.length := by
    rw [hsl0]; simp only [sint.Z]; word
  rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (o + sl.len) by
    rw [hsum, show sint.Z (W64 0x4000000000000000) = 2 ^ 62 from rfl]; omega)]
  try wp_auto
  have hbig : o.toNat + data.length < 2 ^ 63 := by
    have := BitVec.toInt_eq_toNat_cond o; split at this <;> omega
  clear hsum hsl0
  try simp only [os.modelMaxRW]
  have hslz : sint.Z sl.len = (data.length : Int) := by
    have h1 := Hlen.1; have h2 := Hlen.2
    simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  have hL63 : data.length < 2 ^ 63 := by omega
  have hsln : sl.len = W64 (data.length : Int) := tw_len sl.len data.length hslz hL63
  have hcap : (data.length : Int) ≤ sint.Z sl.cap := by rw [← hslz]; exact Hwfs.2
  clear Hlen Hwfs
  obtain ⟨nnv, hnnv⟩ : ∃ nnv : w64, nnv = W64 0 := ⟨_, rfl⟩
  ihave Hnnp : (nn_ptr ↦ nnv : IProp GF) $$ [nn]
  · rw [hnnv]; iexact nn
  -- the loop's state: `nn` bytes written, the record's write position `wr` (at most one chunk
  -- past them: an attempt that `EINTR` stopped may have written past `nn`), the tail `m'`, `bs'`
  obtain ⟨m', hm'⟩ : ∃ m', m' = m := ⟨_, rfl⟩
  obtain ⟨bs', hbs'⟩ : ∃ bs', bs' = bs := ⟨_, rfl⟩
  obtain ⟨wr, hwr0⟩ : ∃ wr : Nat, wr = o.toNat := ⟨_, rfl⟩
  have hW0 : (W64 0).toNat = 0 := rfl
  have hnn : nnv.toNat < data.length := by subst hnnv; rw [hW0]; exact hn
  have hwa : o.toNat + nnv.toNat ≤ wr := by subst hnnv hwr0; rw [hW0]; omega
  have hwb : wr ≤ o.toNat + data.length := by subst hwr0; omega
  have hwc : wr ≤ o.toNat + nnv.toNat + 1073741824 := by subst hnnv hwr0; rw [hW0]; omega
  have hre : o.toNat + nnv.toNat = wr ∨
      ∃ q ∈ (bs'.getD (o.toNat + nnv.toNat) (0, [])).2, 0 < q.2 := by
    subst hnnv hwr0; left; rw [hW0]; rfl
  have hm2 : TailMetaL m' bs' (o.toNat + data.length) ∧ m'.size = max m.size wr ∧
      wr ≤ max o.toNat maxBytes ∧ LoWr m' (o.toNat + data.length) := by
    subst hm' hbs' hwr0
    exact ⟨hm.tailMetaL _, twW_init _ _ hin, Nat.le_max_left _ _, hlw.mono (Nat.le_add_right _ _)⟩
  ihave Hm := (show osMeta d.ino (DFrac.own (1 : Qp).half) m ⊢
    osMeta d.ino (DFrac.own (1 : Qp).half) m' by rw [hm']) $$ Hm
  ihave Hb := (show osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs ⊢
    osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs' by rw [hbs']) $$ Hb
  ihave Hv := (show tailVar (W := W) γ ((H, md, cuts, o.toNat, d.ino, none) : TailG) ⊢
    tailVar (W := W) γ ((H, md, cuts, wr, d.ino, none) : TailG) by rw [hwr0]) $$ Hv
  clear hm' hbs' hnnv hwr0 hW0
  wp_for_bind
  iloeb as IH generalizing %m' %bs' %nnv %wr %hnn %hwa %hwb %hwc %hre %hm2 Hm Hb Hv Hk Hosfd Hsl
    Hfd Ho HΦ
  wp_for_step
  -- one attempt, from `nn`
  have hnn63 : nnv.toNat < 2 ^ 63 := Nat.lt_trans hnn hL63
  have hnnz := tw_toInt nnv hnn63
  have hnnn := tw_nat nnv hnn63
  have hsub := tw_sub sl.len nnv data.length hslz (Nat.le_of_lt hnn) hL63
  try wp_auto
  by_cases hA : 1073741824 < data.length - nnv.toNat
  rw [decide_eq_true (show sint.Z (W64 1073741824) < sint.Z (sl.len - nnv) by
    rw [hsub, show sint.Z (W64 1073741824) = 1073741824 from rfl]; exact (tw_dec _ _).2 hA)]
  try wp_auto
  have hmx := tw_addMax nnv (by omega)
  obtain ⟨hs1, hs2, hs3, hs4⟩ := tw_sbBig nnv.toNat data.length _ hcap hA
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z (nnv + W64 1073741824) ∧
      sint.Z (nnv + W64 1073741824) ≤ sint.Z sl.cap := by
    rw [hnnz, hmx]; exact ⟨hs1, hs2, hs3⟩
  rw [if_pos hsb]
  have hsb' : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z (nnv + W64 1073741824) ∧
      sint.Z (nnv + W64 1073741824) ≤ sint.Z sl.len := by
    rw [hnnz, hmx, hslz]; exact ⟨hs1, hs2, hs4⟩
  ihave ⟨Hs0, Hs1, Hs2⟩ := (ownSlice_slice nnv (nnv + W64 1073741824) sl dqs data hsb').1 $$ Hsl
  wp_apply wp_bytes_to_string _ _ dqs $$ Hs1 as Hs1
  ihave Hsl := (ownSlice_slice nnv (nnv + W64 1073741824) sl dqs data hsb').2 $$ [Hs0 Hs1 Hs2]
  · iframe
  have hc : 0 < (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length ∧
      (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length ≤
        data.length - nnv.toNat ∧
      ((subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length =
        data.length - nnv.toNat ∨
       (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length = 1073741824) ∧
      (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length ≤ 1073741824 := by
    have e : sint.nat (nnv + W64 1073741824) = nnv.toNat + 1073741824 := by
      show (sint.Z _).toNat = _; exact tw_toNat_int _ _ hmx
    simp only [subslice, List.length_drop, List.length_take, hnnn, e]
    rw [tw_lenBig _ _ hA]
    exact ⟨by decide, Nat.le_of_lt hA, Or.inr rfl, Nat.le_refl _⟩
  have hcp : subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data <+:
      data.drop nnv.toNat := by
    simp only [subslice, hnnn]; rw [List.drop_take]; exact List.take_prefix _ _
  clear hmx hs1 hs2 hs3 hs4 hsb hsb'
  generalize subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data = chunk at hc hcp ⊢
  rotate_left
  rw [decide_eq_false (show ¬ sint.Z (W64 1073741824) < sint.Z (sl.len - nnv) by
    rw [hsub, show sint.Z (W64 1073741824) = 1073741824 from rfl]; exact mt (tw_dec _ _).1 hA)]
  try wp_auto
  obtain ⟨hs1, hs2, hs3⟩ := tw_sbSmall nnv.toNat data.length _ hcap hnn
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
    rw [hnnz, hslz]; exact ⟨hs1, hs2, hs3⟩
  rw [if_pos hsb]
  have hsb' : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.len := by
    rw [hnnz, hslz]; exact ⟨hs1, hs2, Int.le_refl _⟩
  ihave ⟨Hs0, Hs1, Hs2⟩ := (ownSlice_slice nnv sl.len sl dqs data hsb').1 $$ Hsl
  wp_apply wp_bytes_to_string _ _ dqs $$ Hs1 as Hs1
  ihave Hsl := (ownSlice_slice nnv sl.len sl dqs data hsb').2 $$ [Hs0 Hs1 Hs2]
  · iframe
  have hc : 0 < (subslice (sint.nat nnv) (sint.nat sl.len) data).length ∧
      (subslice (sint.nat nnv) (sint.nat sl.len) data).length ≤ data.length - nnv.toNat ∧
      ((subslice (sint.nat nnv) (sint.nat sl.len) data).length = data.length - nnv.toNat ∨
       (subslice (sint.nat nnv) (sint.nat sl.len) data).length = 1073741824) ∧
      (subslice (sint.nat nnv) (sint.nat sl.len) data).length ≤ 1073741824 := by
    have e : sint.nat sl.len = data.length := by
      show (sint.Z _).toNat = _; rw [hslz]; exact Int.toNat_natCast _
    simp only [subslice, List.length_drop, List.length_take, hnnn, e]
    rw [tw_lenSmall _ _ hA]
    exact ⟨Nat.sub_pos_of_lt hnn, Nat.le_refl _, Or.inl rfl, Nat.le_of_not_lt hA⟩
  have hcp : subslice (sint.nat nnv) (sint.nat sl.len) data <+: data.drop nnv.toNat := by
    simp only [subslice, hnnn]; rw [List.drop_take]; exact List.take_prefix _ _
  clear hs1 hs2 hs3 hsb hsb'
  generalize subslice (sint.nat nnv) (sint.nat sl.len) data = chunk at hc hcp ⊢
  all_goals
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
    have hcne : chunk ≠ [] := List.ne_nil_of_length_pos hc0
    obtain ⟨hoffv, hoffv'⟩ := tw_offAdd o nnv (by omega)
    have hin' : (o + nnv).toNat ≤ m'.size := by rw [hoffv]; exact twW_in _ _ _ _ hwa hm2.2.1
    have hE' : (o + nnv).toNat + chunk.length ≤ o.toNat + data.length := by
      rw [hoffv]; exact twW_E _ _ _ _ hc1 hnn
    have hS' : chunk <+: (tailStream Mr H md cuts).drop (o + nnv).toNat := by
      obtain ⟨t, ht⟩ := hS
      have e : (tailStream Mr H md cuts).drop (o + nnv).toNat = data.drop nnv.toNat ++ t := by
        have e1 : ((tailStream Mr H md cuts).drop o.toNat).drop nnv.toNat =
            (tailStream Mr H md cuts).drop (o + nnv).toNat := by
          rw [List.drop_drop, hoffv]; try (congr 1; omega)
        rw [← e1, ← ht, List.drop_append_of_le_length (by omega)]
      rw [e]; exact hcp.trans (List.prefix_append _ _)
    try wp_auto
    wp_stub os.fsPWrite.impl
    wp_apply wp_tailPWriteStartW Mr R jr r dir γ H md cuts wr m' bs' fd (o + nnv) chunk dq d
      (o.toNat + data.length) _ hwr
      hoffv' (by rw [hoffv]; exact hwa) (by rw [hoffv]; exact hre) hcne hin' hS' hm2.1
      $$ Harea Hosfd Hk Hv Hm Hb as %t %nst %hfr Hosfd Hfl
    wp_apply wp_tailPWriteFinishWNE hS0 Mr R jr r dir γ H md cuts wr d.ino
      ⟨t, (o + nnv).toNat, chunk, nst, m', bs', none⟩ (o.toNat + data.length) _ rfl hfr.1 hm2.1 hin'
      (by show (o + nnv).toNat ≤ wr; rw [hoffv]; exact hwa) hE'
      (hmaxb.imp_left fun hb => by show (o + nnv).toNat < maxBytes; rw [hoffv]; omega) hS'
      $$ Harea Hfl as %k %zs %hke Hk Hv Hm Hb
    generalize he00 : (0 : w64) = e
    dsimp only at hke
    obtain ⟨hk, hke2, hkM, hmL, hmW, hsz, hcand⟩ := hke
    have hnst : 0 < nst := hfr.1
    clear hS' hfr
    rw [hoffv] at hkM hmL hmW hsz hcand hin' hE' ⊢
    obtain ⟨hst1, hst2, hst3⟩ := twW_step m.size wr (o.toNat + nnv.toNat) k m'.size maxBytes o.toNat
      hm2.2.1 hwa hm2.2.2.1 hkM
    have hm2' : TailMetaL (pwPostK true m' (o.toNat + nnv.toNat) chunk k nst)
        (finBytes m' bs' (o.toNat + nnv.toNat) chunk k nst zs) (o.toNat + data.length) ∧
        (pwPostK true m' (o.toNat + nnv.toNat) chunk k nst).size =
          max m.size (max wr (o.toNat + nnv.toNat + k)) ∧
        max wr (o.toNat + nnv.toNat + k) ≤ max o.toNat maxBytes ∧
        LoWr (pwPostK true m' (o.toNat + nnv.toNat) chunk k nst) (o.toNat + data.length) :=
      ⟨hmL, hsz.trans hst1, hst2, hm2.2.2.2.pwK hin' hE' hk⟩
    have hcI := twW_cand (o.toNat + nnv.toNat) wr m'.size m.size k hwa hm2.2.1
    clear hmL hsz hkM
    obtain ⟨hx1, hx2, hx3⟩ := tw_max wr (o.toNat + nnv.toNat + k)
    generalize max wr (o.toNat + nnv.toNat + k) = w' at hx1 hx2 hx3 hm2' hcI ⊢
    try wp_auto
    by_cases he4 : e = W64 4
    · exact absurd (he00.trans he4) (by decide)
    try rw [decide_eq_false he4]
    try wp_auto
    subst he00
    try rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
    try simp only [Bool.not_true]
    try wp_auto
    have hnk := tw_addk nnv k (by omega)
    by_cases hfull : nnv.toNat + k = data.length
    · rw [decide_eq_true (show nnv + W64 (k : Int) = sl.len by
        rw [hsln]; exact (tw_full_iff nnv k data.length (by omega) hL63).2 hfull)]
      try wp_auto
      have ew := tw_full _ _ _ _ _ _ hwb hfull hx1 hx2 hx3
      subst ew
      wp_for_post
      iapply HΦ
      iframe Hsl
      isplitl [Hfd]
      · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
      iframe Hosfd Hk Hv
      isplitr
      · ipureintro; exact ⟨rfl, hsln⟩
      isplitl [Ho]
      · iexists inner; rw [← hsln]; iframe; iassumption
      iexists _, _
      iframe Hm Hb
      have hfu := twW_full o.toNat nnv.toNat data.length k chunk.length hfull hk hc1
      ipureintro
      exact ⟨hmW hfu.1 hfu.2, hm2'.2.1, twW_end _ _ _ _ hm2'.2.2.1 hin, hm2'.2.2.2⟩
    · rw [decide_eq_false (show ¬ nnv + W64 (k : Int) = sl.len by
        rw [hsln]; exact mt (tw_full_iff nnv k data.length (by omega) hL63).1 hfull)]
      try wp_auto
      -- a short write: the next attempt from `nn + k`
      wp_for_post
      inext
      obtain ⟨s1, s2, s3, s4, s5⟩ :=
        tw_short _ _ _ _ _ _ _ hnn hwa hwb hwc hc1 hc2 hk hfull hx1 hx2 hx3
      have hre' : o.toNat + (nnv + W64 (k : Int)).toNat = w' ∨
          ∃ q ∈ ((finBytes m' bs' (o.toNat + nnv.toNat) chunk k nst zs).getD
            (o.toNat + (nnv + W64 (k : Int)).toNat) (0, [])).2, 0 < q.2 := by
        rw [hnk]
        rcases s5 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · rcases twW_cand2 (o.toNat + nnv.toNat + k) wr _ w' hst3 hx2 hx3 with h3 | h3
          · left; rw [← Nat.add_assoc]; exact h3
          · right; rw [← Nat.add_assoc]; exact ⟨_, hcand _ h1 h2 h3, hnst⟩
      iapply IH $$ %(pwPostK true m' (o.toNat + nnv.toNat) chunk k nst)
        %(finBytes m' bs' (o.toNat + nnv.toNat) chunk k nst zs) %(nnv + W64 (k : Int)) %w'
        %(by rw [hnk]; exact s1) %(by rw [hnk]; exact s2) %s3 %(by rw [hnk]; exact s4)
        %hre' %hm2' Hm Hb Hv Hk Hosfd Hsl Hfd Ho HΦ [$] [$] [$] [$] [$] [$] [$] [$]

/-- **The tail's guard with no error** (`wal.tailWriterWNE`): `tailOkW` and the stream's end at most
`maxBytes` (ext4's `s_maxbytes`, `fsExt`'s file size bound: a write reaching it fails with `EFBIG`, which
`NoIoErr` does not exclude, since no write can succeed there), or `M` (the writer's `NoFileMax`, where a
write at or past `maxBytes` only stalls). -/
def tailOkWNE (M : Prop) (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat)
    (o0 : Nat) (ys : List w8) : Prop :=
  tailOkW Mr H md cuts o0 ys ∧ (o0 + ys.length ≤ maxBytes ∨ M)

theorem tailOkWNE_prefix {M : Prop} {Mr : WalMarshal} {H : List (WalOpG WalEnt)} {md : List w8}
    {cuts : List Nat} {o0 : Nat} {xs ys : List w8} (h : xs <+: ys)
    (hy : tailOkWNE M Mr H md cuts o0 ys) : tailOkWNE M Mr H md cuts o0 xs :=
  ⟨tailOkW_prefix h hy.1, hy.2.imp_left fun hb => Nat.le_trans (Nat.add_le_add_left h.length_le _) hb⟩

/-- **The tail's writer with no error** (`wal.tailWriterW` under `NoIoErr`, every inode covered): every
non-empty `Write` of the encoder's bytes (`io.writerStreamPNE`: the page writer never writes an empty
slice) up to `maxBytes` (any, under `NoFileMax`) succeeds; no broken state (`B` false). -/
theorem wal.tailWriterWNE (hS0 : ∀ st i, Sio.ino st i) (Mr : WalMarshal)
    (R : Roots) (jr : Ino) (r : GoString) (f : Loc) (fd : w64) (name dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 sz : Nat) :
    ⊢ walAreaOk walCodec Mr R jr r -∗
      io.writerStreamPNE (wal.fileWi f) (tailOkWNE (Nonempty (FsStepSat (NoFileMax Sio))) Mr H md cuts o0)
        (walTailWS (W := W) f fd name dir γ i H md cuts o0 sz) (fun _ _ => iprop(False)) := by
  iintro #Harea
  unfold io.writerStreamPNE
  iintro !> %out %p %xs %dqp %hok %hx
  iintro !> %Φ ⟨HW, Hp⟩ HΦ
  iunfold walTailWS at HW
  icases HW with ⟨HW, %hob⟩
  iunfold walTailW at HW
  icases HW with ⟨Hf, ⟨%rd, %lo, %lk, Hfd, Hlkt⟩, Ho, Hk, %m, %bs, Hm, Hb, %hmb, Hv⟩
  obtain ⟨hsz, hm, hsz62, hfd0, hlw⟩ := hmb
  obtain ⟨⟨hpre, hle⟩, hmx⟩ := hok
  simp only [List.length_append] at hle hmx
  have hn : 0 < xs.length := List.length_pos_iff.2 hx
  have hoN := os.W64_nat_toNat (o0 + out.length) (by omega)
  have hoI := os.W64_nat_toInt (o0 + out.length) (by omega)
  have hS : xs <+: (tailStream Mr H md cuts).drop (o0 + out.length) := by
    obtain ⟨t, ht⟩ := hpre
    have e1 : ((tailStream Mr H md cuts).drop o0).drop out.length =
        (tailStream Mr H md cuts).drop (o0 + out.length) := by
      rw [List.drop_drop]; try (congr 1; omega)
    rw [← e1, ← ht, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _
  have hin : o0 + out.length ≤ m.size := by rw [hsz]; exact Nat.le_max_right _ _
  wp_apply (wp_tailWriteWNE hS0 Mr R jr r dir γ H md cuts f fd name (DFrac.own 1) p xs dqp
      (W64 ((o0 + out.length : Nat) : Int)) (o0 + out.length) (DFrac.own 1) ⟨i, rd, true, lo, lk⟩ m bs hfd0
      rfl (by rw [hoI]; omega) hoN hn hin (by rw [hoI]; omega) hS hm hlw (hmx.imp_left fun hb => by omega))
    $$ [Harea Hf Ho Hp Hfd Hk Hv Hm Hb] as %n %err ⟨Hf, Hp, Hres⟩
  · unfold tailVar; iframe; iexact Harea
  iapply HΦ
  iframe Hp
  icases Hres with ⟨%hres, Ho, Hfd, Hk, Hv, %m', %bs', Hm, Hb, %hmb⟩
  ileft
  obtain ⟨hmW, hsz', hmax, hlw'⟩ := hmb
  obtain ⟨p1, p2, p3⟩ := twW_post sz (o0 + out.length) xs.length m.size m'.size maxBytes hsz hsz'
    (by rw [hsz]; exact hsz62) (by rw [Nat.add_assoc]; exact hle) hmax hob
  isplitr
  · ipureintro
    refine ⟨hres.1, ?_⟩
    rw [hres.2]; simp only [sint.Z]; rw [os.W64_nat_toInt xs.length (by omega)]
  iunfold walTailWS
  rw [List.length_append, ← Nat.add_assoc]
  isplitl [Hf Hk Hfd Hlkt Ho Hm Hb Hv]
  · iunfold walTailW
    rw [List.length_append, ← Nat.add_assoc]
    iframe Hf Hk
    isplitl [Hfd Hlkt]
    · iexists rd, lo, lk; iframe
    isplitl [Ho]
    · rw [show W64 ((o0 + out.length : Nat) : Int) + W64 (xs.length : Int) =
          W64 ((o0 : Int) + ((out.length + xs.length : Nat) : Int)) by
        simp only [W64]; push_cast; rw [← BitVec.ofInt_add]; congr 1; omega]
      iexact Ho
    iexists m', bs'
    iframe Hm Hb
    isplitr
    · ipureintro; exact ⟨p1, hmW, p2, hfd0, hlw'⟩
    unfold tailVar
    try dsimp only
    iexact Hv
  · ipureintro; exact p3

/-- **What a failed write on the tail leaves, and why it failed** (`wal.tailWriterWE`): its file and fd
(`tailWB`), and a witness: the file system can fail on an inode (`¬ FsNoErrIno`), or the stream's end is
past ext4's `maxBytes`. -/
def tailWBE (o0 : Nat) (f : Loc) (fd : w64) (name : GoString) (i : Ino) (out xs : List w8) : IProp GF :=
  iprop(tailWB f fd name i out xs ∗ ⌜¬ FsNoErrIno ∨ maxBytes < o0 + (out ++ xs).length⌝)

/-- **The tail's writer, its failures witnessed** (`cut`'s flush, W1-E): `wal.tailWriterW` for non-empty
writes, a failed write leaving `tailWBE`: when the file system cannot fail on an inode and the stream
ends by `maxBytes`, `wal.tailWriterWNE` (at the `IoSet` of `FsNoErrIno`) says the write succeeds. -/
theorem wal.tailWriterWE (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (f : Loc) (fd : w64)
    (name dir : GoString) (γ : GName) (i : Ino) (H : List (WalOpG WalEnt)) (md : List w8)
    (cuts : List Nat) (o0 sz : Nat) :
    ⊢ walAreaOk walCodec Mr R jr r -∗
      io.writerStreamPNE (wal.fileWi f) (tailOkW Mr H md cuts o0)
        (walTailWS (W := W) f fd name dir γ i H md cuts o0 sz) (tailWBE o0 f fd name i) := by
  iintro #Harea
  unfold io.writerStreamPNE
  iintro !> %out %p %xs %dqp %hok %hx
  by_cases hc : FsNoErrIno ∧ o0 + (out ++ xs).length ≤ maxBytes
  · obtain ⟨⟨Sio', hi, h1, -, -⟩, hb⟩ := hc
    haveI := h1
    ihave #Hw := wal.tailWriterWNE (Sio := Sio') hi Mr R jr r f fd name dir γ i H md cuts o0 sz $$ Harea
    iunfold io.writerStreamPNE at Hw
    iintro !> %Φ Hpre HΦ
    have hok' : tailOkWNE (Nonempty (FsStepSat (NoFileMax Sio'))) Mr H md cuts o0 (out ++ xs) := ⟨hok, Or.inl hb⟩
    ihave Hw2 := Hw $$ %out %p %xs %dqp %hok' %hx
    iapply Hw2 $$ [Hpre]
    · iexact Hpre
    iintro !> %n %err ⟨Hp, Hres⟩
    iapply HΦ
    iframe Hp
    icases Hres with (Hok | ⟨-, -, HF⟩)
    · ileft; iexact Hok
    · iexfalso; iexact HF
  · ihave #Hw := wal.tailWriterW Mr R jr r f fd name dir γ i H md cuts o0 sz $$ Harea
    iunfold io.writerStreamP at Hw
    iintro !> %Φ Hpre HΦ
    ihave Hw2 := Hw $$ %out %p %xs %dqp %hok
    iapply Hw2 $$ [Hpre]
    · iexact Hpre
    iintro !> %n %err ⟨Hp, Hres⟩
    iapply HΦ
    iframe Hp
    icases Hres with (Hok | ⟨%he, #Hek, HB⟩)
    · ileft; iexact Hok
    · iright
      iframe Hek
      isplitr
      · ipureintro; exact he
      unfold tailWBE
      iframe HB
      ipureintro
      by_cases hn : FsNoErrIno
      · right; exact Nat.lt_of_not_le (fun hle => hc ⟨hn, hle⟩)
      · left; exact hn

end tail

end WalFs
end EtcdGrove
end Perennial

end
