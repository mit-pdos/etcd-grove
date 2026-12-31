/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchResponse__PbModelSize.lean`: as `RangeResponse`'s (the
`Header` by its own `PbModelSize(cached)`, under its witness when cached), then each scalar's part (`WatchId`,
`Created`, `Canceled`, `CompactRevision`, `CancelReason`, `Fragment`: as `LeaseTimeToLiveResponse`'s and
`AuthenticateResponse`'s, each `if` joined with `wp_join` into the running sum claimed under the size bound,
`watchRespS1` ... `watchRespS6`), then a range loop over `Events` (as `RangeResponse`'s over `Kvs`): each element's
size by `Event`'s `PbModelSize(cached)` (under its witness when cached), the running sum `eventRepSize` of the
elements so far, and, uncached, their witnesses collected; the cache stored into the level's invariant (frozen) or
struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance watchResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem watchResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem watchResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem watchRespFresh_split (l : Loc) (c : WatchRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss -∗ ss ↦*□ ps -∗
      (if fr then watchRespFresh l c else True) -∗
      (if fr then guardF (watchRespSize c) (pbFresh etcdserverpb.WatchResponse l c.uf (watchRespSize c)) else True) ∗
      (if fr then watchRespSubFresh ph ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold watchRespFresh
    iintro #HH #HP #HS ⟨#Hpf, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem watchRespSubFresh_hdr (ph : Loc) (ps : List Loc) (h : HdrC) (x : w64) (cr ca : Bool) (y : w64)
    (s : List w8) (f : Bool) (es : List EventC) (u : List w8) (fr : Bool) :
    (if fr then watchRespSubFresh (GF := GF) ph ps ⟨some h, x, cr, ca, y, s, f, es, u⟩ else True) ⊢
      (if fr then guardF (hdrSize h) (hdrFresh ph h) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold watchRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem watchRespSubFresh_ev (ph : Loc) (ps : List Loc) (c : WatchRespC) (j : Nat) (p : Loc) (e : EventC)
    (hp : ps[j]? = some p) (he : c.events[j]? = some e) (fr : Bool) :
    (if fr then watchRespSubFresh (GF := GF) ph ps c else True) ⊢
      (if fr then guardF (eventSize e) (eventFresh p e) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold watchRespSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (eventSize b) (eventFresh (GF := GF) a b)) hp he)
    iexact H

/-- The collected witnesses, one element more. -/
theorem watchResp_eventFresh_acc_step (ps : List Loc) (es : List EventC) (j : Nat) (p : Loc) (e : EventC) (P : Prop)
    (hp : ps[j]? = some p) (he : es[j]? = some e) :
    (⌜P⌝ -∗ [∗list] q;x ∈ ps.take j;es.take j, guardF (eventSize x) (eventFresh (GF := GF) q x)) -∗
      (⌜P⌝ -∗ guardF (eventSize e) (eventFresh p e)) -∗
      (⌜P⌝ -∗ [∗list] q;x ∈ ps.take (j + 1);es.take (j + 1), guardF (eventSize x) (eventFresh q x)) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, he]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem watchResp_evRecSize_of_mem_le (es : List EventC) (j : Nat) (e : EventC) (he : es[j]? = some e) :
    eventRecSize e ≤ eventRepSize es :=
  eventRepSize_mem_le es e (List.mem_of_getElem? he)

/-! ### The running sum: `Header`'s part, then each scalar's -/

abbrev watchRespS0 (c : WatchRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)
abbrev watchRespS1 (c : WatchRespC) : Nat := watchRespS0 c + varSize c.watchId
abbrev watchRespS2 (c : WatchRespC) : Nat := watchRespS1 c + (if c.created then 2 else 0)
abbrev watchRespS3 (c : WatchRespC) : Nat := watchRespS2 c + (if c.canceled then 2 else 0)
abbrev watchRespS4 (c : WatchRespC) : Nat := watchRespS3 c + varSize c.compactRevision
abbrev watchRespS5 (c : WatchRespC) : Nat := watchRespS4 c + EtcdPb.lenSize c.cancelReason
abbrev watchRespS6 (c : WatchRespC) : Nat := watchRespS5 c + (if c.fragment then 2 else 0)

theorem watchRespSize_eq (c : WatchRespC) :
    watchRespSize c = watchRespS6 c + eventRepSize c.events + c.uf.length := by
  simp only [watchRespSize, watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5,
    watchRespS6]

theorem watchResp_hdrBound (c : WatchRespC) (h : HdrC) (hh : c.header = some h)
    (hb : watchRespSize c < 2 ^ 63) : hdrSize h < 2 ^ 63 := by
  have hs := watchRespSize_eq c
  simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6, hh,
    EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem watchResp_pre0 (c : WatchRespC) (hh : c.header = none) :
    sint.Z (W64 0) = (watchRespS0 c : Nat) := by
  simp [watchRespS0, hh, EtcdPb.optLenSize]

theorem watchResp_preH (c : WatchRespC) (h : HdrC) (hh : c.header = some h) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : watchRespSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (watchRespS0 c : Nat) := by
  have hs := watchRespSize_eq c
  simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6, hh,
    EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp

theorem watchResp_S_le (c : WatchRespC) :
    watchRespS0 c ≤ watchRespS1 c ∧ watchRespS1 c ≤ watchRespS2 c ∧ watchRespS2 c ≤ watchRespS3 c ∧
      watchRespS3 c ≤ watchRespS4 c ∧ watchRespS4 c ≤ watchRespS5 c ∧ watchRespS5 c ≤ watchRespS6 c ∧
      watchRespS6 c ≤ watchRespSize c := by
  have hs := watchRespSize_eq c
  simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs ⊢
  omega

/-- A set `int64`'s part (its tag and varint). -/
theorem watchResp_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

/-- A set `bool`'s part (its tag and the one-byte varint of `1`). -/
theorem watchResp_boolStep (nv : w64) (A : Nat) (v : Nat) (hv : v = 1) (hn : sint.Z nv = A)
    (hb : A + 2 < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize v : Int)) = (A + 2 : Nat) := by
  subst hv
  have : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

/-- A non-empty string's part (its tag, length and bytes). -/
theorem watchResp_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem watchResp_f1X (c : WatchRespC) (nv x : w64) (hxc : c.watchId = x) (hx : ¬ x = 0)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS0 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (watchRespS1 c : Nat) := by
  intro hb; subst hxc
  have hl := (watchResp_S_le c).2.2.2.2.2.2
  have hs := watchRespSize_eq c
  have := watchResp_varStep nv c.watchId (watchRespS0 c) hx (hn hb) (by simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs hl ⊢; omega)
  rw [this]

theorem watchResp_f1Z (c : WatchRespC) (nv x : w64) (hxc : c.watchId = x) (hx : x = 0)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS0 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS1 c : Nat) := by
  intro hb; subst hxc; rw [hn hb]; simp [watchRespS1, varSize, hx]

theorem watchResp_f2T (c : WatchRespC) (nv : w64) (hbc : c.created = true)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS1 c : Nat)) (v : Nat) (hv : v = 1) :
    watchRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize v : Int)) = (watchRespS2 c : Nat) := by
  intro hb
  have hl := (watchResp_S_le c).2.2.2.2.2.2
  have hs := watchRespSize_eq c
  have e : (watchRespS2 c : Nat) = watchRespS1 c + 2 := by simp only [watchRespS2, hbc, ↓reduceIte]
  rw [e]
  exact watchResp_boolStep nv (watchRespS1 c) v hv (hn hb) (by simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs hl ⊢; simp only [hbc, ↓reduceIte] at hs hl ⊢; omega)

theorem watchResp_f2F (c : WatchRespC) (nv : w64) (hbc : c.created = false)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS1 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS2 c : Nat) := by
  intro hb; rw [hn hb]; simp [watchRespS2, hbc]

theorem watchResp_f3T (c : WatchRespC) (nv : w64) (hbc : c.canceled = true)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS2 c : Nat)) (v : Nat) (hv : v = 1) :
    watchRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize v : Int)) = (watchRespS3 c : Nat) := by
  intro hb
  have hl := (watchResp_S_le c).2.2.2.2.2.2
  have hs := watchRespSize_eq c
  have e : (watchRespS3 c : Nat) = watchRespS2 c + 2 := by simp only [watchRespS3, hbc, ↓reduceIte]
  rw [e]
  exact watchResp_boolStep nv (watchRespS2 c) v hv (hn hb) (by simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs hl ⊢; simp only [hbc, ↓reduceIte] at hs hl ⊢; omega)

theorem watchResp_f3F (c : WatchRespC) (nv : w64) (hbc : c.canceled = false)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS2 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS3 c : Nat) := by
  intro hb; rw [hn hb]; simp [watchRespS3, hbc]

theorem watchResp_f4X (c : WatchRespC) (nv x : w64) (hxc : c.compactRevision = x) (hx : ¬ x = 0)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS3 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (watchRespS4 c : Nat) := by
  intro hb; subst hxc
  have hl := (watchResp_S_le c).2.2.2.2.2.2
  have hs := watchRespSize_eq c
  have := watchResp_varStep nv c.compactRevision (watchRespS3 c) hx (hn hb) (by simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs hl ⊢; omega)
  rw [this]

theorem watchResp_f4Z (c : WatchRespC) (nv x : w64) (hxc : c.compactRevision = x) (hx : x = 0)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS3 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS4 c : Nat) := by
  intro hb; subst hxc; rw [hn hb]; simp [watchRespS4, varSize, hx]

theorem watchResp_f5X (c : WatchRespC) (nv : w64) (e : List w8) (hec : c.cancelReason = e) (he : ¬ e = [])
    (hle : e.length < 2 ^ 63) (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS4 c : Nat)) :
    watchRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) = (watchRespS5 c : Nat) := by
  intro hb; subst hec
  have hl := (watchResp_S_le c).2.2.2.2.2.2
  have hs := watchRespSize_eq c
  exact watchResp_strStep nv c.cancelReason _ he hle (hn hb) (by simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs hl ⊢; omega)

theorem watchResp_f5Z (c : WatchRespC) (nv : w64) (e : List w8) (hec : c.cancelReason = e) (he : e = [])
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS4 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS5 c : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [watchRespS5, EtcdPb.lenSize, he]

theorem watchResp_f6T (c : WatchRespC) (nv : w64) (hbc : c.fragment = true)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS5 c : Nat)) (v : Nat) (hv : v = 1) :
    watchRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize v : Int)) = (watchRespS6 c : Nat) := by
  intro hb
  have hl := (watchResp_S_le c).2.2.2.2.2.2
  have hs := watchRespSize_eq c
  have e : (watchRespS6 c : Nat) = watchRespS5 c + 2 := by simp only [watchRespS6, hbc, ↓reduceIte]
  rw [e]
  exact watchResp_boolStep nv (watchRespS5 c) v hv (hn hb) (by simp only [watchRespS0, watchRespS1, watchRespS2, watchRespS3, watchRespS4, watchRespS5, watchRespS6] at hs hl ⊢; simp only [hbc, ↓reduceIte] at hs hl ⊢; omega)

theorem watchResp_f6F (c : WatchRespC) (nv : w64) (hbc : c.fragment = false)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS5 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS6 c : Nat) := by
  intro hb; rw [hn hb]; simp [watchRespS6, hbc]

/-! ### The loop over `Events` and the end -/

theorem watchResp_loop0 (c : WatchRespC) (nv : w64)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS6 c : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS6 c + eventRepSize (c.events.take 0) : Nat) := by
  intro hb; rw [hn hb]; simp [eventRepSize]

/-- One element's size added to the running sum. -/
theorem watchResp_loopStep (c : WatchRespC) (j : Nat) (e : EventC) (he : c.events[j]? = some e)
    (nv kw : w64) (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS6 c + eventRepSize (c.events.take j) : Nat))
    (hkw : eventSize e < 2 ^ 63 → sint.Z kw = eventSize e) :
    watchRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (watchRespS6 c + eventRepSize (c.events.take (j + 1)) : Nat) := by
  intro hb
  have hle := eventRepSize_take_le c.events (j + 1)
  rw [eventRepSize_take_succ c.events j e he] at hle ⊢
  have hs := watchRespSize_eq c
  have hkr : eventRecSize e = 1 + varintSize (eventSize e) + eventSize e := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((watchRespS6 c + eventRepSize (c.events.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem watchResp_loopEnd (c : WatchRespC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : watchRespSize c < 2 ^ 63 → sint.Z nv = (watchRespS6 c + eventRepSize c.events : Nat)) :
    watchRespSize c < 2 ^ 63 → sint.Z (nv + L) = watchRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [watchRespSize_eq] at hb; omega)]
  rw [watchRespSize_eq]
  push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem WatchResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EventSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG)) :
    WatchResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := watchRespRoC_cells l c $$ Hro
  iunfold watchRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold watchRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HW, #HCr, #HCa, #HR, #HN, #HF, #HP, #HS, #Hh, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := watchRespFresh_split l c ph ss ps fr $$ HH HP HS Hfr
  ihave Hpf := guardF_ite fr (watchRespSize c) (pbFresh etcdserverpb.WatchResponse l c.uf (watchRespSize c)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.WatchResponse l c.uf (watchRespSize c)
    (fr && decide (watchRespSize c < 2 ^ 63)) $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.WatchResponse l c.uf γ sc o (watchRespSize c)
    (fr && decide (watchRespSize c < 2 ^ 63)) $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (guardFr (hcf rfl) hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h
  -- the size: `Header`'s, the scalars', each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, x, cr, ca, y, s, fr2, ks, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhg := watchRespSubFresh_hdr ph ps h x cr ca y s fr2 ks u fr $$ Hsf
       ihave #Hhf := guardF_ite fr (hdrSize h) (hdrFresh ph h) $$ Hhg
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h _ (fr && decide (hdrSize h < 2 ^ 63))) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv = (watchRespS0 rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact watchResp_pre0 rc (by subst hrc; rfl)
        | exact watchResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (guardFr (hcf rfl) (watchResp_hdrBound rc h (by subst hrc; rfl) hb)))
              (watchResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `WatchId`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv1 = (watchRespS1 rc : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Created`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv2 = (watchRespS2 rc : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
  -- `Canceled`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv3 = (watchRespS3 rc : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv4 = (watchRespS4 rc : Nat)⌝)
      with [n m] as ⟨%nv4, n, m, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
  -- `CancelReason`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv5 = (watchRespS5 rc : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : s.length ≠ 0 := (by word); exact watchResp_f5X rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv4)
             | exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : s.length ≠ 0 := (by word); exact watchResp_f5X rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv4)
             | exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : s.length ≠ 0 := (by word); exact watchResp_f5X rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv4)
             | exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
  -- `Fragment`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv6" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv6 = (watchRespS6 rc : Nat)⌝)
      with [n m] as ⟨%nv6, n, m, %Hnv6⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.events = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (eventSize e) (eventFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜watchRespSize rc < 2 ^ 63 →
          sint.Z nv = (watchRespS6 rc + eventRepSize (rc.events.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      exact ⟨by omega, watchResp_loop0 rc nv6 Hnv6⟩
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => eventRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := watchRespSubFresh_ev _ ps _ j p en hp hen fr $$ Hsf
      ihave #Hxf := guardF_ite fr (eventSize en) (eventFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_EventSize p en _ (fr && decide (eventSize en < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.events[j]? = some en := by subst hrc; exact hen
      have hkb : watchRespSize rc < 2 ^ 63 → eventSize en < 2 ^ 63 := by
        intro hb
        have := watchResp_evRecSize_of_mem_le rc.events j en hen'
        rw [watchRespSize_eq] at hb
        unfold eventRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (watchResp_eventFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxg)
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      exact watchResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw hb | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (guardFr (hcf rfl) hb)) hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.events = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : watchRespSize rc < 2 ^ 63 → sint.Z nv = (watchRespS6 rc + eventRepSize rc.events : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- the unknown fields, then the cache
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : watchRespSize rc < 2 ^ 63 → sint.Z M = watchRespSize rc := by
          rw [hM]
          exact watchResp_loopEnd rc _ us.len hul' Hn'
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iinv Hinv with >Hi Hclose
        all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
        icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
        iintro Hclose2
        inext
        iexists sc'
        iframe Hsc
        iintro Hsc
        imod Hclose2 with -
        imod pbCacheSt_store_set etcdserverpb.WatchResponse l _ γ sc' o' _ _
            (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
              (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st', _, o''; iframe
        imodintro
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; exact key
        · iintro %Hc
          first
            | (exfalso; revert Hc; simp; done)
            | (unfold watchRespFresh
               isplitl [Hrf]
               · iapply guardF_intro
                 iintro %h1
                 unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact h1
               iexists _, _, _
               iframe HH HP HS
               unfold watchRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply guardF_intro; iintro %h1; iapply Hhfr; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩
                    · iapply Hacc; ipureintro; first | rfl | trivial)
                 | (isplitr
                    · itrivial
                    · iapply Hacc; ipureintro; first | rfl | trivial))

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem watchRespOwnPre_split (sc : w32) (ph : Loc) (ps : List Loc) (c : WatchRespC) (cached : Bool) :
    (if cached then ⌜watchRespSize c < 2 ^ 63 → sc = cacheStore (watchRespSize c)⌝ ∗ watchRespSubFresh (GF := GF) ph ps c
      else True) ⊢
      ⌜cached = true → watchRespSize c < 2 ^ 63 → sc = cacheStore (watchRespSize c)⌝ ∗
        (if cached then watchRespSubFresh ph ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem WatchResponse.PbModelSize.wp_proofOwnedV
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EventSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG)) :
    WatchResponse.PbModelSize.specOwnedV (GF := GF) (hG := hG) := by
  intro l sv c ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := watchRespOwnPre_split sv.sizeCache' sv.Header' ps c cached $$ Hpre
  iunfold watchRespOwnV at Hown
  icases Hown with ⟨Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hwi, hcr, hca, hcrv, hcn, hfr, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, ph, WI, CR, CA, CRV, CN, FR, ss, us, sc⟩
  simp only at hwi hcr hca hcrv hcn hfr Hul Hsc0 Hsl ⊢
  subst WI CR CA CRV CN FR
  iStructNamed Hl
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl0]; wp_auto)
  rotate_left
  -- cached: the size cache (the size: the caller's premise)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists sc
  iframe sizeCache
  iintro sizeCache
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  · have hsc := Hsc0 rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold watchRespOwnV
      isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      have hsc := hsc hsz
      refine ⟨?_, hsc⟩
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iexact Hsf
  -- the size: `Header`'s, the scalars', each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, x, cr, ca, y, s, fr2, ks, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | (ihave #Hhg := watchRespSubFresh_hdr ph ps _ _ _ _ _ _ _ _ _ _ $$ Hsf
            ihave #Hhf := guardF_ite _ (hdrSize h) (hdrFresh ph h) $$ Hhg)
         | (ihave #Hsf0 := Hsf
            iunfold watchRespSubFresh at Hsf0
            icases Hsf0 with ⟨#H, -⟩
            ihave #Hhg := watchResp_iteT _ $$ H
            ihave #Hhf := guardF_ite true (hdrSize h) (hdrFresh ph h) $$ Hhg)
         | ihave #Hhf := watchResp_iteF (hdrFresh (GF := GF) ph h)
       wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv = (watchRespS0 rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact watchResp_pre0 rc (by subst hrc; rfl)
        | exact watchResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (guardFr rfl (watchResp_hdrBound rc h (by subst hrc; rfl) hb)))
              (watchResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `WatchId`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "WatchId" ∷ l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦ x ∗
        "%Hnv1" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv1 = (watchRespS1 rc : Nat)⌝)
      with [n m WatchId] as ⟨%nv1, n, m,WatchId, %Hnv1⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact watchResp_f1X rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact watchResp_f1Z rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Created`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Created" ∷ l.[etcdserverpb.WatchResponse, go!"Created"] ↦ cr ∗
        "%Hnv2" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv2 = (watchRespS2 rc : Nat)⌝)
      with [n m Created] as ⟨%nv2, n, m,Created, %Hnv2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f2T rc nv1 (by subst hrc; first | rfl | assumption) Hnv1 _ (by first | rfl | decide | simp)
             | exact watchResp_f2F rc nv1 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv1)
  -- `Canceled`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Canceled" ∷ l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦ ca ∗
        "%Hnv3" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv3 = (watchRespS3 rc : Nat)⌝)
      with [n m Canceled] as ⟨%nv3, n, m,Canceled, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f3T rc nv2 (by subst hrc; first | rfl | assumption) Hnv2 _ (by first | rfl | decide | simp)
             | exact watchResp_f3F rc nv2 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv2)
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "CompactRevision" ∷ l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦ y ∗
        "%Hnv4" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv4 = (watchRespS4 rc : Nat)⌝)
      with [n m CompactRevision] as ⟨%nv4, n, m,CompactRevision, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact watchResp_f4X rc nv3 _ (by subst hrc; rfl) _g Hnv3)
             | exact watchResp_f4Z rc nv3 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv3)
  -- `CancelReason`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "CancelReason" ∷ l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦ s ∗
        "%Hnv5" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv5 = (watchRespS5 rc : Nat)⌝)
      with [n m CancelReason] as ⟨%nv5, n, m,CancelReason, %Hnv5⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : s.length ≠ 0 := (by word); exact watchResp_f5X rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv4)
             | exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : s.length ≠ 0 := (by word); exact watchResp_f5X rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv4)
             | exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : s.length ≠ 0 := (by word); exact watchResp_f5X rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv4)
             | exact watchResp_f5Z rc nv4 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv4)
  -- `Fragment`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "Fragment" ∷ l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦ fr2 ∗
        "%Hnv6" ∷ ⌜watchRespSize rc < 2 ^ 63 → sint.Z nv6 = (watchRespS6 rc : Nat)⌝)
      with [n m Fragment] as ⟨%nv6, n, m,Fragment, %Hnv6⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply wp_EncodeBool | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | exact watchResp_f6T rc nv5 (by subst hrc; first | rfl | assumption) Hnv5 _ (by first | rfl | decide | simp)
             | exact watchResp_f6F rc nv5 (by subst hrc; first | rfl | assumption | (apply Bool.eq_false_iff.mpr; assumption)) Hnv5)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.events = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (eventSize e) (eventFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜watchRespSize rc < 2 ^ 63 →
          sint.Z nv = (watchRespS6 rc + eventRepSize (rc.events.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      exact ⟨by omega, watchResp_loop0 rc nv6 Hnv6⟩
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => eventRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | (ihave #Hxg := watchRespSubFresh_ev _ ps _ j p en hp hen _ $$ Hsf
           ihave #Hxf := guardF_ite _ (eventSize en) (eventFresh p en) $$ Hxg)
        | (ihave #Hsf' := Hsf
           iunfold watchRespSubFresh at Hsf'
           icases Hsf' with ⟨-, #H⟩
           ihave #Hxg := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (eventSize b) (eventFresh (GF := GF) a b)) hp hen) $$ H
           ihave #Hxt := watchResp_iteT _ $$ Hxg
           ihave #Hxf := guardF_ite true (eventSize en) (eventFresh p en) $$ Hxt)
        | ihave #Hxf := watchResp_iteF (eventFresh (GF := GF) p en)
      wp_apply (wp_EventSize p en _ _ (fun h h' => by first | exact guardFr h h' | cases h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.events[j]? = some en := by subst hrc; exact hen
      have hkb : watchRespSize rc < 2 ^ 63 → eventSize en < 2 ^ 63 := by
        intro hb
        have := watchResp_evRecSize_of_mem_le rc.events j en hen'
        rw [watchRespSize_eq] at hb
        unfold eventRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (watchResp_eventFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
          | iexact Hxg
      ipureintro
      refine ⟨hj, ?_⟩
      exact watchResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw hb | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (guardFr rfl hb)) hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.events = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : watchRespSize rc < 2 ^ 63 → sint.Z nv = (watchRespS6 rc + eventRepSize rc.events : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- the unknown fields, then the cache
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : watchRespSize rc < 2 ^ 63 → sint.Z M = watchRespSize rc := by
          rw [hM]
          exact watchResp_loopEnd rc _ us.len hul' Hn'
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
        iintro Hclose
        inext
        iexists _
        iframe sizeCache
        iintro sizeCache
        imod Hclose with -
        imodintro
        wp_auto
        iapply HΦ
        iexists _
        isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events unknownFields sizeCache HUs HS]
        · unfold watchRespOwnV
          isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
          simp only [optHdr]
          try iframe #
          isplitl [HS]
          · iexists ds; iexact HS
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · first
            | iexact Hsf
            | (unfold watchRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply guardF_intro; iintro %h1; iapply Hhfr; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩
                    · iapply Hacc; ipureintro; first | rfl | trivial)
                 | (isplitr
                    · itrivial
                    · iapply Hacc; ipureintro; first | rfl | trivial))

/-- **`specOwned` from `specOwnedV`** (the struct value hidden again). -/
theorem WatchResponse.PbModelSize.specOwned_of_V
    (hV : WatchResponse.PbModelSize.specOwnedV (GF := GF) (hG := hG)) :
    WatchResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph ss ps cached
  wp_start_folded as ⟨Hown, Hpre⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  icases (watchRespOwnP_iff_V l c sc ph ss ps).1 $$ Hown with ⟨%v, Hown, %He⟩
  obtain ⟨hph, hss, hsc⟩ := He
  subst hph hss hsc
  wp_apply (hV l v c ps cached) $$ [$Hat $Hown $Hpre] as %n ⟨%sc', Hown, %Hn, Hw⟩
  iapply HΦ
  iexists sc'
  isplitl [Hown]
  · iapply (watchRespOwnP_iff_V l c sc' v.Header' v.Events' ps).2
    iexists { v with sizeCache' := sc' }
    iframe Hown
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  iframe Hw
  ipureintro; exact Hn

set_option maxHeartbeats 400000 in
theorem WatchResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EventSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG)) :
    WatchResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  WatchResponse.PbModelSize.specOwned_of_V (WatchResponse.PbModelSize.wp_proofOwnedV wp_SizeVarint
    wp_EncodeBool wp_LoadInt32 wp_StoreInt32 wp_HdrSize wp_EventSize)

end proof

end EtcdGrove
end Perennial
