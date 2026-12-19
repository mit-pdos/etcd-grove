/-
Lean-first (no Rocq counterpart).

# The view's laws, pure and persistence (#100, 2026-12-19)

`KVView.lean`'s vocabulary, the facts a client and the wrapper's proofs use:

- **The empty prefix changes nothing** (`pfxEnd_nil`, `OpFull.pfx_nil`, `CmpModel.pfx_nil`,
  `TxnModel.pfx_nil`; `EtcdKv.unpfx_zero` and the responses'): `kvViewRaw.law`'s request and reply are the
  raw `*kv`'s.
- **Prefixes compose** (`pfxEnd_append`, `OpFull.pfx_append`, `CmpModel.pfx_append`, `TxnModel.pfx_append`):
  `NewKV`'s law, the outer wrapper's prefix `q` then the inner view's `p`, is the view at `p ++ q`. The from-key
  end composes through `prefixRangeEnd_append`, with no premise on the prefixes.
- **A reply whose keys the caller owns persists to the read-only one** (`rangeRespMsgK_persist`, ...): what a
  client that only reads keeps (the raw specs' `rangeRespMsg`, `putRespMsg`, `delRespMsg`, `txnRespMsg`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

/-! ## The empty prefix -/

theorem prefixRangeEnd_nil : prefixRangeEnd [] = [W8 0] := by
  simp [prefixRangeEnd]

theorem pfxEnd_nil (e : GoString) : pfxEnd [] e = e := by
  unfold pfxEnd
  split
  · next h => exact h.symm
  · split
    · next h => rw [prefixRangeEnd_nil, h]
    · simp

theorem OpFull.pfx_nil (o : OpFull) : o.pfx [] = o := by
  unfold OpFull.pfx; rw [pfxEnd_nil]; simp

theorem CmpModel.pfx_nil (c : CmpModel) : c.pfx [] = c := by
  unfold CmpModel.pfx; rw [pfxEnd_nil]; simp

theorem CmpModel.map_pfx_nil (cs : List CmpModel) : cs.map (CmpModel.pfx []) = cs := by
  have h : CmpModel.pfx [] = id := funext CmpModel.pfx_nil
  rw [h, List.map_id]

mutual
theorem TxnOp.pfx_nil : ∀ t : TxnOp, t.pfx [] = t
  | .get o => by simp [TxnOp.pfx, OpFull.pfx_nil]
  | .put k v l => by simp [TxnOp.pfx]
  | .delete o => by simp [TxnOp.pfx, OpFull.pfx_nil]
  | .putKeep k v => by simp [TxnOp.pfx]
  | .putIgnVal k l => by simp [TxnOp.pfx]
  | .txn cs ts es => by
    simp only [TxnOp.pfx, CmpModel.map_pfx_nil, TxnOp.pfxL_nil ts, TxnOp.pfxL_nil es]

theorem TxnOp.pfxL_nil : ∀ ts : List TxnOp, TxnOp.pfxL [] ts = ts
  | [] => by simp [TxnOp.pfxL]
  | t :: ts => by simp only [TxnOp.pfxL, TxnOp.pfx_nil t, TxnOp.pfxL_nil ts]
end

theorem TxnModel.pfx_nil (t : TxnModel) : t.pfx [] = t := by
  simp only [TxnModel.pfx, CmpModel.map_pfx_nil, TxnOp.pfxL_nil]

theorem EtcdKv.unpfx_zero (v : EtcdKv) : v.unpfx 0 = v := by
  simp [EtcdKv.unpfx]

theorem EtcdKv.map_unpfx_zero (vs : List EtcdKv) : vs.map (EtcdKv.unpfx 0) = vs := by
  have h : EtcdKv.unpfx 0 = id := funext EtcdKv.unpfx_zero
  rw [h, List.map_id]

theorem RangeRespM.unpfx_zero (m : RangeRespM) : m.unpfx 0 = m := by
  simp [RangeRespM.unpfx, EtcdKv.map_unpfx_zero]

theorem PutRespM.unpfx_zero (m : PutRespM) : m.unpfx 0 = m := by
  cases m with
  | mk h p => cases p <;> simp [PutRespM.unpfx, EtcdKv.unpfx_zero]

theorem DelRespM.unpfx_zero (m : DelRespM) : m.unpfx 0 = m := by
  simp [DelRespM.unpfx, EtcdKv.map_unpfx_zero]

mutual
theorem OpRespM.unpfx_zero : ∀ r : OpRespM, r.unpfx 0 = r
  | .range rev kvs more count => by simp [OpRespM.unpfx, EtcdKv.map_unpfx_zero]
  | .put rev prev => by cases prev <;> simp [OpRespM.unpfx, EtcdKv.unpfx_zero]
  | .delete rev k prevs => by simp [OpRespM.unpfx, EtcdKv.map_unpfx_zero]
  | .txn rev ok rs => by simp only [OpRespM.unpfx, OpRespM.unpfxL_zero rs]

theorem OpRespM.unpfxL_zero : ∀ rs : List OpRespM, OpRespM.unpfxL 0 rs = rs
  | [] => by simp [OpRespM.unpfxL]
  | r :: rs => by simp only [OpRespM.unpfxL, OpRespM.unpfx_zero r, OpRespM.unpfxL_zero rs]
end

theorem TxnRespM.unpfx_zero (m : TxnRespM) : m.unpfx 0 = m := by
  simp only [TxnRespM.unpfx, OpRespM.unpfxL_zero]

/-! ## Composing prefixes -/

theorem dropWhile_eq_cons_not {α} (P : α → Bool) : ∀ (l : List α) {b : α} {r : List α},
    l.dropWhile P = b :: r → ¬ (P b = true)
  | [], _, _, h => by simp at h
  | x :: xs, b, r, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_eq_cons_not P xs h
    · next hx => cases h; simpa using hx

/-- `prefixRangeEnd` of `p ++ q`: `p` followed by `q`'s, unless every byte of `q` is `0xff` (then `p`'s). -/
theorem prefixRangeEnd_append (p q : GoString) :
    prefixRangeEnd (p ++ q) =
      if prefixRangeEnd q = [W8 0] then prefixRangeEnd p else p ++ prefixRangeEnd q := by
  unfold prefixRangeEnd
  rw [List.reverse_append, List.dropWhile_append]
  cases hq : q.reverse.dropWhile (fun b => b == W8 255) with
  | nil => simp
  | cons b r =>
    have hb : ¬ ((b == W8 255) = true) := by
      exact dropWhile_eq_cons_not (fun b => b == W8 255) q.reverse hq
    have hne : ¬ (r.reverse ++ [b + W8 1] = [W8 0]) := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      simp only [List.reverse_nil, List.nil_append, List.cons.injEq, _root_.and_true] at h
      have : b = W8 255 := by bv_omega
      rw [this] at hb
      exact hb (by decide)
    simp [List.reverse_append]
    intro h
    exact absurd h hne

theorem prefixRangeEnd_ne_nil (p : GoString) : prefixRangeEnd p ≠ [] := by
  unfold prefixRangeEnd
  split <;> simp

theorem pfxEnd_append (p q e : GoString) : pfxEnd p (pfxEnd q e) = pfxEnd (p ++ q) e := by
  by_cases he : e = []
  · subst he; simp [pfxEnd]
  by_cases h0 : e = [W8 0]
  · subst h0
    have h1 : pfxEnd q [W8 0] = prefixRangeEnd q := by simp [pfxEnd]
    have h2 : pfxEnd (p ++ q) [W8 0] = prefixRangeEnd (p ++ q) := by simp [pfxEnd]
    rw [h1, h2, prefixRangeEnd_append]
    by_cases hq : prefixRangeEnd q = [W8 0]
    · simp only [hq, ↓reduceIte]; simp [pfxEnd]
    · have hn := prefixRangeEnd_ne_nil q
      unfold pfxEnd
      simp only [hq, hn, ↓reduceIte]
  · have hqe : q ++ e ≠ [] := by simp [he]
    have hqe0 : q ++ e ≠ [W8 0] := by
      intro h
      cases q with
      | nil => exact h0 h
      | cons a q' =>
        have hl := congrArg List.length h
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hl
        exact he (List.eq_nil_of_length_eq_zero (by omega))
    have h1 : pfxEnd q e = q ++ e := by unfold pfxEnd; simp only [he, h0, ↓reduceIte]
    have h2 : pfxEnd (p ++ q) e = p ++ q ++ e := by unfold pfxEnd; simp only [he, h0, ↓reduceIte]
    rw [h1, h2]
    unfold pfxEnd
    simp only [hqe, hqe0, ↓reduceIte, List.append_assoc]

theorem OpFull.pfx_append (p q : GoString) (o : OpFull) : (o.pfx q).pfx p = o.pfx (p ++ q) := by
  unfold OpFull.pfx; simp [pfxEnd_append]

theorem CmpModel.pfx_append (p q : GoString) (c : CmpModel) : (c.pfx q).pfx p = c.pfx (p ++ q) := by
  unfold CmpModel.pfx; simp [pfxEnd_append]

theorem CmpModel.map_pfx_append (p q : GoString) (cs : List CmpModel) :
    (cs.map (CmpModel.pfx q)).map (CmpModel.pfx p) = cs.map (CmpModel.pfx (p ++ q)) := by
  simp [Function.comp_def, CmpModel.pfx_append]

mutual
theorem TxnOp.pfx_append (p q : GoString) : ∀ t : TxnOp, (t.pfx q).pfx p = t.pfx (p ++ q)
  | .get o => by simp [TxnOp.pfx, OpFull.pfx_append]
  | .put k v l => by simp [TxnOp.pfx]
  | .delete o => by simp [TxnOp.pfx, OpFull.pfx_append]
  | .putKeep k v => by simp [TxnOp.pfx]
  | .putIgnVal k l => by simp [TxnOp.pfx]
  | .txn cs ts es => by
    simp only [TxnOp.pfx, CmpModel.map_pfx_append, TxnOp.pfxL_append p q ts, TxnOp.pfxL_append p q es]

theorem TxnOp.pfxL_append (p q : GoString) :
    ∀ ts : List TxnOp, TxnOp.pfxL p (TxnOp.pfxL q ts) = TxnOp.pfxL (p ++ q) ts
  | [] => by simp [TxnOp.pfxL]
  | t :: ts => by simp only [TxnOp.pfxL, TxnOp.pfx_append p q t, TxnOp.pfxL_append p q ts]
end

theorem TxnModel.pfx_append (p q : GoString) (t : TxnModel) : (t.pfx q).pfx p = t.pfx (p ++ q) := by
  simp only [TxnModel.pfx, CmpModel.map_pfx_append, TxnOp.pfxL_append]

/-! ## What `namespace.prefixInterval` computes for the from-key end -/

/-- **`prefixInterval`'s from-key end, as Go computes it** (`util.go`): the prefix with its last byte below
`0xff` incremented and the `0xff` bytes after it turned into `0x00` (kept, not dropped); `[0]` if there is no
such byte. -/
def goPfxEnd (p : GoString) : GoString :=
  match p.reverse.dropWhile (fun b => b == W8 255) with
  | [] => [W8 0]
  | b :: r => r.reverse ++ [b + W8 1] ++
      List.replicate (p.reverse.takeWhile (fun b => b == W8 255)).length (W8 0)

/-- **Under `nsPfxOk`, Go's from-key end is `GetPrefixRangeEnd`'s** (no trailing `0xff` byte to keep, or no
byte to increment). -/
theorem goPfxEnd_ok (p : GoString) (h : nsPfxOk p) : goPfxEnd p = prefixRangeEnd p := by
  unfold goPfxEnd prefixRangeEnd
  cases hd : p.reverse.dropWhile (fun b => b == W8 255) with
  | nil => rfl
  | cons b r =>
    have ht : p.reverse.takeWhile (fun b => b == W8 255) = [] := by
      rcases h with h | h
      · cases hp : p.reverse with
        | nil => simp
        | cons x xs =>
          have hx : x ≠ W8 255 := by
            intro hx
            apply h
            rw [← List.head?_reverse, hp, hx]
            rfl
          simp only [List.takeWhile_cons]
          have : (x == W8 255) = false := by simpa using hx
          rw [this]; rfl
      · exfalso
        have hb := dropWhile_eq_cons_not (fun b => b == W8 255) p.reverse hd
        have hmem : b ∈ p.reverse := (List.dropWhile_sublist _).subset (by rw [hd]; simp)
        apply hb
        rw [h b (List.mem_reverse.1 hmem)]
        decide
    rw [ht]
    simp

/-- `goPfxEnd` when the loop stops at `i`: the byte `b` there below `0xff`, only `0xff` after it. -/
theorem goPfxEnd_of_lt (p : GoString) (i : Nat) (b : w8) (hi : p[i]? = some b) (hb : b ≠ W8 255)
    (hafter : ∀ j, i < j → ∀ x, p[j]? = some x → x = W8 255) :
    goPfxEnd p = p.take i ++ [b + W8 1] ++ List.replicate (p.length - 1 - i) (W8 0) := by
  obtain ⟨hil, hib⟩ := List.getElem?_eq_some_iff.1 hi
  have hp : p = p.take i ++ b :: p.drop (i + 1) := by
    have h := List.take_append_drop i p
    rw [List.drop_eq_getElem_cons hil, hib] at h
    exact h.symm
  have hall : ∀ a ∈ (p.drop (i + 1)).reverse, (a == W8 255) = true := by
    intro a ha
    rw [List.mem_reverse] at ha
    obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
    have := hafter (i + 1 + k) (by omega) a (by
      rw [← hka, List.getElem_drop]; exact List.getElem?_eq_getElem _)
    simp [this]
  have hrev : p.reverse = (p.drop (i + 1)).reverse ++ b :: (p.take i).reverse := by
    have h : p.reverse = (p.take i ++ b :: p.drop (i + 1)).reverse := by rw [← hp]
    rw [h]; simp
  have hbf : (b == W8 255) = false := by simpa using hb
  unfold goPfxEnd
  rw [hrev, List.dropWhile_append_of_pos hall, List.takeWhile_append_of_pos hall]
  simp only [List.dropWhile_cons, hbf, List.takeWhile_cons, Bool.false_eq_true, ↓reduceIte,
    List.reverse_reverse, List.append_nil, List.length_reverse, List.length_drop]
  congr 2
  omega

/-- `goPfxEnd` of a prefix of `0xff` bytes only (the empty one included): `[0]`. -/
theorem goPfxEnd_of_all (p : GoString) (h : ∀ x ∈ p, x = W8 255) : goPfxEnd p = [W8 0] := by
  unfold goPfxEnd
  have hall : ∀ a ∈ p.reverse, (a == W8 255) = true := by
    intro a ha; simp [h a (List.mem_reverse.1 ha)]
  have : p.reverse.dropWhile (fun b => b == W8 255) = [] := by
    have := List.dropWhile_append_of_pos (l₂ := []) hall
    simpa using this
  rw [this]

/-- **The range end `namespace.prefixInterval(pfx, key, end)` returns** (Go's): empty for an empty end,
`goPfxEnd pfx` for `[0]`, `pfx ++ end` otherwise. -/
def nsEndGo (p e : GoString) : GoString :=
  if e = [] then [] else if e = [W8 0] then goPfxEnd p else p ++ e

/-- Under `nsPfxOk`, `prefixInterval`'s range end is the view's (`pfxEnd`). -/
theorem nsEndGo_ok (p e : GoString) (h : nsPfxOk p) : nsEndGo p e = pfxEnd p e := by
  unfold nsEndGo pfxEnd
  rw [goPfxEnd_ok p h]

/-! ## Persisting a reply whose keys the caller owns -/

namespace client

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

theorem kvIsK_persist (l : Loc) (v : EtcdKv) : kvIsK (GF := GF) l v ⊢ |==> txn.kvIs l v := by
  unfold kvIsK txn.kvIs
  iintro ⟨%ks, %vs, Hk, #H1, #H2, #H3, #H4, #H5, #H6, #H7, %Hn⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hk with #Hk
  imodintro
  iexists ks, vs
  iframe #
  ipureintro; exact Hn

theorem kvsIsK_persist : ∀ (ps : List Loc) (kvs : List EtcdKv),
    kvsIsK (GF := GF) ps kvs ⊢ |==> txn.kvsIs ps kvs
  | [], [] => by
    unfold kvsIsK txn.kvsIs
    iintro -
    imodintro
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %p %v %Hp
    simp at Hp
  | p :: ps, v :: vs => by
    iintro H
    unfold kvsIsK
    icases H with ⟨H1, H2⟩
    imod kvIsK_persist p v $$ H1 with #H1
    ihave H2' : iprop(kvsIsK (GF := GF) ps vs) $$ [H2]
    · unfold kvsIsK; iexact H2
    imod kvsIsK_persist ps vs $$ H2' with #H2
    imodintro
    unfold txn.kvsIs
    icases H2 with ⟨%Hl, #H2⟩
    isplitr
    · ipureintro; simp [Hl]
    imodintro
    iintro %i %q %w %Hq %Hw
    cases i with
    | zero =>
      simp at Hq Hw
      subst Hq Hw
      iexact H1
    | succ i =>
      simp at Hq Hw
      ispecialize H2 $$ %i %q %w %Hq %Hw
      iexact H2
  | [], _ :: _ => by
    unfold kvsIsK; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    unfold kvsIsK; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl

theorem rangeRespMsgK_persist (l : Loc) (m : RangeRespM) :
    rangeRespMsgK (GF := GF) l m ⊢ |==> rangeRespMsg l m := by
  unfold rangeRespMsgK rangeRespRecv rangeRespMsg
  iintro ⟨⟨%Hnn, %h, #HH, #Hh, #HM, #HC⟩, %sl, %ps, #HK, #Hsl, Hkvs⟩
  imod kvsIsK_persist ps m.kvs $$ Hkvs with #Hkvs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

theorem putRespMsgK_persist (l : Loc) (m : PutRespM) :
    putRespMsgK (GF := GF) l m ⊢ |==> putRespMsg l m := by
  rcases m with ⟨hdr, _ | v⟩
  · unfold putRespMsgK putRespMsg
    dsimp only
    iintro ⟨#Hnn, %h, %pk, #HH, #Hh, #HP, #Hpk⟩
    imodintro
    iframe #
  · unfold putRespMsgK putRespMsg
    dsimp only
    iintro ⟨#Hnn, %h, %pk, #HH, #Hh, #HP, #Hpk, Hv⟩
    imod kvIsK_persist pk v $$ Hv with #Hv
    imodintro
    iframe #

theorem delRespMsgK_persist (l : Loc) (m : DelRespM) :
    delRespMsgK (GF := GF) l m ⊢ |==> delRespMsg l m := by
  unfold delRespMsgK delRespMsg
  iintro ⟨%Hnn, %h, %sl, %ps, #HH, #Hh, #HD, #HP, #Hsl, Hkvs⟩
  imod kvsIsK_persist ps m.prevs $$ Hkvs with #Hkvs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

mutual
theorem opRespMsgK_persist (p : Loc) : ∀ m : OpRespM,
    opRespMsgK (GF := GF) p m ⊢ |==> opRespMsg p m
  | .range rev kvs more count => by
    unfold opRespMsgK opRespMsg txn.rangeResponseIs
    iintro ⟨#Hnn, %w, %r, %h, %sl, %ps, #HR, #HW, #Hr, #HH, #Hh, #HV, #HK, #Hsl, Hkvs, #HM, #HC⟩
    imod kvsIsK_persist ps kvs $$ Hkvs with #Hkvs
    imodintro
    iframe #
  | .put rev prev => by
    cases prev with
    | none =>
      unfold opRespMsgK opRespMsg txn.putResponseIs
      iintro ⟨#Hnn, %w, %r, %h, %pk, #HR, #HW, #Hr, #HH, #Hh, #HV, #HP, #Hpk⟩
      imodintro
      iframe #
    | some v =>
      unfold opRespMsgK opRespMsg txn.putResponseIs
      dsimp only
      iintro ⟨#Hnn, %w, %r, %h, %pk, #HR, #HW, #Hr, #HH, #Hh, #HV, #HP, #Hpk, Hv⟩
      imod kvIsK_persist pk v $$ Hv with #Hv
      imodintro
      isplitr
      · iexact Hnn
      iexists w, r
      isplitr
      · iexact HR
      isplitr
      · iexact HW
      isplitr
      · iexact Hr
      iexists h, pk
      iframe #
  | .delete rev n prevs => by
    unfold opRespMsgK opRespMsg
    iintro ⟨#Hnn, %w, %r, #HR, #HW, #Hr, %h, %sl, %ps, #HH, #Hh, #HV, #HD, #HP, #Hsl, Hkvs⟩
    imod kvsIsK_persist ps prevs $$ Hkvs with #Hkvs
    imodintro
    iframe #
  | .txn rev ok resps => by
    unfold opRespMsgK opRespMsg
    iintro ⟨#Hnn, %w, %r, %h, %sl, %ps, #HR, #HW, #Hr, #HH, #Hh, #HV, #HS, #HP, #Hsl, Hrs⟩
    imod opRespsMsgK_persist ps resps $$ Hrs with #Hrs
    imodintro
    iframe #

theorem opRespsMsgK_persist : ∀ (ps : List Loc) (ms : List OpRespM),
    opRespsMsgK (GF := GF) ps ms ⊢ |==> opRespsMsg ps ms
  | [], [] => by
    unfold opRespsMsgK opRespsMsg
    iintro -
    imodintro
    ipureintro; trivial
  | p :: ps, m :: ms => by
    unfold opRespsMsgK opRespsMsg
    iintro ⟨H1, H2⟩
    imod opRespMsgK_persist p m $$ H1 with #H1
    imod opRespsMsgK_persist ps ms $$ H2 with #H2
    imodintro
    iframe #
  | [], _ :: _ => by unfold opRespsMsgK; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold opRespsMsgK; iintro H; iexfalso; iexact H
end

theorem txnRespMsgK_persist (l : Loc) (m : TxnRespM) :
    txnRespMsgK (GF := GF) l m ⊢ |==> txnRespMsg l m := by
  unfold txnRespMsgK txnRespMsg
  iintro ⟨%Hnn, %h, %sl, %ps, #HH, #Hh, #HS, #HR, #Hsl, Hrs⟩
  imod opRespsMsgK_persist ps m.resps $$ Hrs with #Hrs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

end laws

end client

end EtcdGrove
end Perennial
