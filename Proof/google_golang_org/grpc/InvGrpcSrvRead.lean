/-
**What the server's reader learns of the client's bytes** (#81 group S, stage A9: the grpc model's
`HandleStreams`, `models/grpc/model_transport.go`). Internal to grpc (not in `etc/api/grpc.txt`);
proved laws, no axiom.

* `rawHead_prefix` (pure): a frame read as its kind `k`, a length `be32 q.length` and `q` (what
  `readFrameKind` and `readHeaderBlock` return), a prefix of a head frame followed by anything, is that
  frame: `k` is `frameHead` and `q` is the frame's block.
* `cli_read_rawHead` (the read side of `cli_read_head`): what the server read after the preface, a
  kind and a header block `q` that `parseBlock` parses to `fs`, under the client's protocol
  `grpcCliP Svc`, is the client's own head: its frame (`headFrame fs`, so the data frames after it are
  read by `cli_read_data`/`cli_read_close`), well formed (`headOk`), with lower-case names
  (`headKeysLower`, what `operateHeaders` asks), and the call it opens (`callHeadIs`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvHead
public import Proof.google_golang_org.grpc.InvGrpcRead
public import Proof.encoding.base64.RoundTrip
public import Spec.google_golang_org.grpc.serverTransport__operateHeaders
import all Proof.google_golang_org.grpc.InvGrpcCallLib

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-- **A raw head frame is the frame it is a prefix of** (see the file header). -/
theorem rawHead_prefix {k : w8} {q q0 y : List w8} (hq : q.length < 2 ^ 32) (hq0 : q0.length < 2 ^ 32)
    (h : k :: (be32 q.length ++ q) <+: frameHead :: (be32 q0.length ++ q0) ++ y) :
    k = frameHead ∧ q = q0 := by
  rw [List.cons_append, List.cons_prefix_cons] at h
  obtain ⟨hk, z, hz⟩ := h
  refine ⟨hk, ?_⟩
  rw [List.append_assoc, List.append_assoc] at hz
  obtain ⟨hb, hz⟩ := List.append_inj hz (by simp)
  have hl : q.length = q0.length := be32_inj hq hq0 hb
  exact (List.append_inj hz hl).1

/-- **`decodeMetadataHeader` decodes what grpc's client writes** for a `-bin` value
(`encodeBinHeader`, `RawStdEncoding`): either decoder, by the text's length, gives the bytes back. -/
theorem binHdrDec_b64Raw (d : List w8) : grpcHdr.binHdrDec (b64Raw d) = some d := by
  unfold grpcHdr.binHdrDec
  split
  · rename_i h
    exact base64.stdDec_rawStdEnc d (base64.rawStdEnc_len4 d h)
  · exact base64.rawStdDec_rawStdEnc d

/-! ## The metadata `operateHeaders` makes of the head (pure) -/

/-- `operateHeaders`' header errors are never cleared. -/
theorem ohStep_herr (a : OHAcc) (f : GoString × GoString) (h : (ohStep a f).herr = false) :
    a.herr = false := by
  unfold ohStep at h
  repeat' split at h
  all_goals simp_all

/-- `operateHeaders`' protocol errors are never cleared. -/
theorem ohStep_perr (a : OHAcc) (f : GoString × GoString) (h : (ohStep a f).perr = false) :
    a.perr = false := by
  unfold ohStep at h
  repeat' split at h
  all_goals simp_all

theorem ohFold_herr : ∀ (fs : List (GoString × GoString)) (a : OHAcc),
    (fs.foldl ohStep a).herr = false → a.herr = false
  | [], _, h => h
  | f :: fs, a, h => ohStep_herr a f (ohFold_herr fs (ohStep a f) h)

theorem ohFold_perr : ∀ (fs : List (GoString × GoString)) (a : OHAcc),
    (fs.foldl ohStep a).perr = false → a.perr = false
  | [], _, h => h
  | f :: fs, a, h => ohStep_perr a f (ohFold_perr fs (ohStep a f) h)

/-- A field of another name leaves a key's values as they are. -/
theorem ohStep_md_ne (a : OHAcc) (f : GoString × GoString) (k : GoString) (h : f.1 ≠ k) :
    (ohStep a f).md k = a.md k := by
  have h' : k ≠ f.1 := Ne.symm h
  unfold ohStep
  repeat' split
  all_goals simp [mdApp, h']

/-- A header `isReservedHeader` names is a key grpc sets itself. -/
theorem reservedHdr_reserved {k : GoString} (h : grpcHdr.reservedHdr k) : grpcReservedKey k := by
  unfold grpcHdr.reservedHdr at h
  unfold grpcReservedKey
  rcases h with h | h
  · left
    cases k with
    | nil => cases h
    | cons c t =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨t, rfl⟩
  · simp only [grpcHdr.reservedHdrs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A field of a key grpc does not set**, in a loop that ends with no error: its value, decoded,
appended to the key's values. -/
theorem ohStep_md_eq (a : OHAcc) (k v : GoString) (hk : ¬ grpcReservedKey k)
    (he : (ohStep a (k, v)).herr = false) (hp : (ohStep a (k, v)).perr = false) :
    ∃ r, grpcHdr.mdHdrDec k v = some r ∧ (ohStep a (k, v)).md k = some ((a.md k).getD [] ++ [r]) := by
  have hne : ∀ x : GoString, grpcReservedKey x → k ≠ x := fun x hx e => hk (e ▸ hx)
  have h1 := hne go!"content-type" (by unfold grpcReservedKey; decide)
  have h2 := hne go!"grpc-accept-encoding" (by unfold grpcReservedKey; decide)
  have h3 := hne go!"grpc-encoding" (by unfold grpcReservedKey; decide)
  have h4 := hne go!":method" (by unfold grpcReservedKey; decide)
  have h5 := hne go!":path" (by unfold grpcReservedKey; decide)
  have h6 := hne go!"grpc-timeout" (by unfold grpcReservedKey; decide)
  have hr : ¬ (grpcHdr.reservedHdr k ∧ k ∉ grpcHdr.whitelistedHdrs) :=
    fun h => hk (reservedHdr_reserved h.1)
  unfold ohStep at he hp ⊢
  simp only [h1, h2, h3, h4, h5, h6, hr, ↓reduceIte] at he hp ⊢
  by_cases hc : k = go!"connection"
  · simp [hc] at hp
  · simp only [hc, ↓reduceIte] at he hp ⊢
    cases hd : grpcHdr.mdHdrDec k v with
    | none => rw [hd] at he; simp at he
    | some r => exact ⟨r, rfl, by simp [mdApp]⟩

/-- **The loop's values of a key grpc does not set**, when it ends with no error: the head's values of
the key, decoded, appended to those it started with. -/
theorem ohFold_md (k : GoString) (hk : ¬ grpcReservedKey k) :
    ∀ (fs : List (GoString × GoString)) (a : OHAcc),
      (fs.foldl ohStep a).herr = false → (fs.foldl ohStep a).perr = false →
      (((fs.foldl ohStep a).md k).getD []).map some =
        ((a.md k).getD []).map some ++ (fieldVals fs k).map (grpcHdr.mdHdrDec k)
  | [], a, _, _ => by simp [fieldVals]
  | f :: fs, a, he, hp => by
    simp only [List.foldl_cons] at he hp ⊢
    rw [ohFold_md k hk fs (ohStep a f) he hp]
    have he1 := ohFold_herr fs _ he
    have hp1 := ohFold_perr fs _ hp
    by_cases e : f.1 = k
    · obtain ⟨k', v⟩ := f
      simp only at e
      subst e
      obtain ⟨r, hd, hm⟩ := ohStep_md_eq a k' v hk he1 hp1
      rw [hm]
      simp [fieldVals, hd]
    · rw [ohStep_md_ne a f k e]
      simp [fieldVals, e]

/-- The `:authority`/`host` fix-up leaves every other key as it is. -/
theorem ohFinalMd_other (md : GoString → Option (List GoString)) (k : GoString)
    (h1 : k ≠ go!":authority") (h2 : k ≠ go!"host") : ohFinalMd md k = md k := by
  unfold ohFinalMd
  split
  · cases md go!"host" <;> simp [h1, h2]
  · simp [h2]

/-- **The metadata a dispatched stream's context holds, at a key grpc does not set**: the head's values
of the key, each decoded as `decodeMetadataHeader` does. -/
theorem ohRun_md (fs : List (GoString × GoString)) (k : GoString) (hk : ¬ grpcReservedKey k)
    (he : (ohRun fs).herr = false) (hp : (ohRun fs).perr = false) :
    ((ohFinalMd (ohRun fs).md k).getD []).map some = (fieldVals fs k).map (grpcHdr.mdHdrDec k) := by
  have ha : k ≠ go!":authority" := fun e => hk (by subst e; unfold grpcReservedKey; decide)
  have hh : k ≠ go!"host" := fun e => hk (by subst e; unfold grpcReservedKey; decide)
  rw [ohFinalMd_other _ k ha hh]
  have := ohFold_md k hk fs OHAcc.init he hp
  simp only [OHAcc.init, Option.getD_none, List.map_nil, List.nil_append] at this
  exact this

/-- The loop's keys are the head's (or those it started with). -/
theorem ohFold_keys (k : GoString) : ∀ (fs : List (GoString × GoString)) (a : OHAcc),
    (fs.foldl ohStep a).md k ≠ none → a.md k ≠ none ∨ k ∈ fs.map Prod.fst
  | [], _, h => .inl h
  | f :: fs, a, h => by
    simp only [List.foldl_cons] at h
    rcases ohFold_keys k fs (ohStep a f) h with h' | h'
    · by_cases e : f.1 = k
      · right; simp [← e]
      · left; rwa [ohStep_md_ne a f k e] at h'
    · right; simp only [List.map_cons, List.mem_cons]; exact .inr h'

/-- **The final metadata's keys** are the head's, and `:authority`. -/
theorem ohRun_keys (fs : List (GoString × GoString)) (k : GoString)
    (h : ohFinalMd (ohRun fs).md k ≠ none) : k ∈ go!":authority" :: fs.map Prod.fst := by
  have hk : ∀ k, (ohRun fs).md k ≠ none → k ∈ fs.map Prod.fst := fun k h =>
    (ohFold_keys k fs OHAcc.init h).resolve_left (by simp [OHAcc.init])
  have hha : (go!"host" : GoString) ≠ go!":authority" := by decide
  unfold ohFinalMd at h
  by_cases e1 : k = go!":authority"
  · subst e1; exact List.mem_cons_self
  refine List.mem_cons_of_mem _ (hk k ?_)
  by_cases e2 : k = go!"host"
  · exfalso
    subst e2
    split at h
    · cases hm : (ohRun fs).md go!"host" <;> simp only [hm] at h <;> simp_all
    · simp at h
  · split at h
    · cases hm : (ohRun fs).md go!"host" <;> simp only [hm] at h <;> simp_all
    · simpa [e2] using h

/-! ## A finite code of a function's metadata -/

/-- **The code of the metadata `f`** over the keys `ks` (its entries at `ks`, in order). -/
def mdCodeOf (ks : List GoString) (f : GoString → Option (List GoString)) : List (GoString × List GoString) :=
  ks.filterMap fun k => (f k).map fun v => (k, v)

theorem mdCodeOf_lookup (f : GoString → Option (List GoString)) (k : GoString) :
    ∀ ks : List GoString, (mdCodeOf ks f).lookup k = if k ∈ ks then f k else none
  | [] => by simp [mdCodeOf]
  | k' :: ks => by
    have ih := mdCodeOf_lookup f k ks
    unfold mdCodeOf at ih ⊢
    cases hf : f k' with
    | none =>
      simp only [List.filterMap_cons, hf, Option.map_none]
      rw [ih]
      by_cases e : k = k'
      · subst e; simp [hf]
      · simp [e]
    | some v =>
      simp only [List.filterMap_cons, hf, Option.map_some, List.lookup_cons]
      by_cases e : k = k'
      · subst e; simp [hf]
      · have : (k == k') = false := by simp [e]
        rw [this]
        rw [ih]
        simp [e]

/-- **A metadata with finitely many keys has a code** (`GrpcMdCode`): over a list of keys that holds
every key it has. -/
theorem mdCodeOf_md (ks : List GoString) (f : GoString → Option (List GoString))
    (h : ∀ k, f k ≠ none → k ∈ ks) : GrpcMdCode.md (some (mdCodeOf ks f)) = some f := by
  unfold GrpcMdCode.md
  simp only [Option.map_some, Option.some.injEq]
  funext k
  rw [mdCodeOf_lookup]
  split
  · rfl
  · rename_i hk
    cases hf : f k with
    | none => rfl
    | some v => exact absurd (h k (by simp [hf])) hk

/-! ## The data frames after the head (pure) -/

/-- **A data frame read as its kind, a 5-byte header and a body** (what `readData` returns, the header's
last four bytes the body's length), after data frames `A`, in a client's data frames `ds` and what follows
them: the header is the body's (`grpcMsgHdr`), the body below `2 ^ 32` bytes, and `A ++ [bs]` is a prefix
of `ds`. -/
theorem rawData_prefix (hdr bs : List w8) (hh : hdr.length = 5) (hb : be32v (hdr.drop 1) = bs.length) :
    ∀ (A ds : List (List w8)) (c x : List w8),
    (∀ b ∈ A, b.length < 2 ^ 32) → (∀ b ∈ ds, b.length < 2 ^ 32) →
    (c = [] ∨ c = closeFrame) → (x = [] ∨ x = cancelFrame) →
    (A.map dataFrame).flatten ++ frameData :: (hdr ++ bs) <+: (ds.map dataFrame).flatten ++ c ++ x →
    hdr = grpcMsgHdr bs ∧ bs.length < 2 ^ 32 ∧ A ++ [bs] <+: ds
  | [], [], c, x, _, _, hc, hx, h => by
    exfalso
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at h
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;>
      simp (config := { decide := true }) [closeFrame, cancelFrame, frameClose, frameCancel,
        frameData] at h
  | [], b :: B, c, x, _, hB, _, _, h => by
    have hbl := hB b (by simp)
    simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
      dataFrame, grpcMsgHdr, List.cons_append, List.cons_prefix_cons, List.append_assoc] at h
    obtain ⟨-, z, hz⟩ := h
    rw [List.append_assoc, ← List.cons_append] at hz
    obtain ⟨hh', hz2⟩ := List.append_inj hz (by simp [hh])
    subst hh'
    have hl : bs.length = b.length := by
      rw [← hb]; simp only [List.drop_succ_cons, List.drop_zero]
      rw [← List.append_nil (be32 b.length), be32v_be32 _ _ hbl]
    have hbb := (List.append_inj hz2 hl).1
    subst hbb
    exact ⟨rfl, hbl, by simp⟩
  | a :: A, [], c, x, _, _, hc, hx, h => by
    exfalso
    simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil,
      List.nil_append, List.append_assoc] at h
    exact dataFrame_ne_ctl a _ c x hc hx h
  | a :: A, b :: B, c, x, hA, hB, hc, hx, h => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := dataFrame_append_prefix (hA a (by simp)) (hB b (by simp)) h
    rw [← List.append_assoc (List.map dataFrame B).flatten] at h'
    obtain ⟨h1, h2, h3⟩ := rawData_prefix hdr bs hh hb A B c x (fun b hm => hA b (by simp [hm]))
      (fun b hm => hB b (by simp [hm])) hc hx h'
    exact ⟨h1, h2, by simpa using h3⟩

/-- **What may follow what a client wrote after its head**: after data frames `A` and its close `c` and
cancel `x` (each possibly empty), a data frame or a close only when neither was written, a cancel only
when none was. -/
theorem next_kind_ok (k : w8) (A ds : List (List w8)) (c x c' x' y : List w8)
    (hA : ∀ b ∈ A, b.length < 2 ^ 32) (hds : ∀ b ∈ ds, b.length < 2 ^ 32)
    (hc : c = [] ∨ c = closeFrame) (hx : x = [] ∨ x = cancelFrame)
    (hc' : c' = [] ∨ c' = closeFrame) (hx' : x' = [] ∨ x' = cancelFrame)
    (h : (A.map dataFrame).flatten ++ c ++ x ++ k :: y <+: (ds.map dataFrame).flatten ++ c' ++ x') :
    ((k = frameData ∨ k = frameClose) → c = [] ∧ x = []) ∧ (k = frameCancel → x = []) := by
  have hpre : (A.map dataFrame).flatten <+: (ds.map dataFrame).flatten ++ c' ++ x' :=
    (List.prefix_append _ _).trans ((List.prefix_append _ _).trans ((List.prefix_append _ _).trans h))
  obtain ⟨B, rfl⟩ := dataFrames_prefix A ds c' x' hA hds hc' hx' hpre
  simp only [List.map_append, List.flatten_append, List.append_assoc] at h
  rw [List.prefix_append_right_inj] at h
  have hB : ∀ b ∈ B, b.length < 2 ^ 32 := fun b hm => hds b (by simp [hm])
  cases B with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at h
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      rcases hx' with rfl | rfl <;>
      simp_all (config := { decide := true }) [List.cons_prefix_cons, closeFrame, cancelFrame,
        frameClose, frameCancel, frameData]
  | cons b B =>
    simp only [List.map_cons, List.flatten_cons, dataFrame, List.cons_append, List.append_assoc] at h
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;>
      simp_all (config := { decide := true }) [List.cons_prefix_cons, closeFrame, cancelFrame,
        frameClose, frameCancel, frameData]

/-- `operateHeaders`' loop keeps every key's values non-empty. -/
theorem ohFold_nonempty : ∀ (fs : List (GoString × GoString)) (a : OHAcc),
    (∀ k vs, a.md k = some vs → vs ≠ []) →
    ∀ k vs, (fs.foldl ohStep a).md k = some vs → vs ≠ []
  | [], _, h => h
  | f :: fs, a, h => by
    apply ohFold_nonempty fs (ohStep a f)
    intro k vs hv
    by_cases e : f.1 = k
    · have hmd : ∀ (md : GoString → Option (List GoString)) (v : GoString),
          (∀ k vs, md k = some vs → vs ≠ []) → ∀ k vs, mdApp md f.1 v k = some vs → vs ≠ [] := by
        intro md v hmd k vs hv
        unfold mdApp at hv
        split at hv
        · cases hv; simp
        · exact hmd k vs hv
      unfold ohStep at hv
      repeat' split at hv
      all_goals first
        | exact hmd _ _ h k vs hv
        | exact h k vs hv
    · rw [ohStep_md_ne a f k e] at hv
      exact h k vs hv

/-- The `:authority`/`host` fix-up keeps every key's values non-empty. -/
theorem ohFinalMd_nonempty (md : GoString → Option (List GoString))
    (h : ∀ k vs, md k = some vs → vs ≠ []) : ∀ k vs, ohFinalMd md k = some vs → vs ≠ [] := by
  intro k vs hv
  unfold ohFinalMd at hv
  split at hv
  · cases hh : md go!"host" with
    | none => rw [hh] at hv; exact h k vs hv
    | some hl =>
      rw [hh] at hv
      dsimp only at hv
      split at hv
      · cases hv; exact h _ _ hh
      · split at hv
        · cases hv
        · exact h k vs hv
  · dsimp only at hv
    split at hv
    · cases hv
    · exact h k vs hv

/-- **The metadata a dispatched stream carries meets the head** (`grpcFieldsMd`, the deposit's
condition): `operateHeaders`' final metadata, when it dispatched (no header or protocol error). -/
theorem ohRun_fieldsMd (fs : List (GoString × GoString)) (he : (ohRun fs).herr = false)
    (hp : (ohRun fs).perr = false) : grpcFieldsMd fs (some (ohFinalMd (ohRun fs).md)) := by
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · have h := ohRun_md fs k hk he hp
    have hv : metadata.mdVals (some (ohFinalMd (ohRun fs).md)) k = (ohFinalMd (ohRun fs).md k).getD [] := by
      simp [metadata.mdVals]
    rw [hv]
    split
    · rename_i hb
      have : (fieldVals fs k).map (grpcHdr.mdHdrDec k) = (fieldVals fs k).map grpcHdr.binHdrDec := by
        apply List.map_congr_left; intro v _; simp [grpcHdr.mdHdrDec, hb]
      rw [← this, h]
    · rename_i hb
      have : (fieldVals fs k).map (grpcHdr.mdHdrDec k) = (fieldVals fs k).map some := by
        apply List.map_congr_left; intro v _; simp [grpcHdr.mdHdrDec, hb]
      rw [this] at h
      have h2 := congrArg (List.map (fun o : Option GoString => o.getD [])) h
      simpa [List.map_map, Function.comp_def] using h2
  · have hne := ohFinalMd_nonempty _ (ohFold_nonempty fs OHAcc.init (by simp [OHAcc.init])) k
    simp only [mdGet, Option.bind_some]
    intro h
    exact hne [] h rfl

/-- The code of the server's final metadata (`mdCodeOf`), which denotes it. -/
def ohMdCode (fs : List (GoString × GoString)) : GrpcMdCode :=
  some (mdCodeOf (go!":authority" :: fs.map Prod.fst) (ohFinalMd (ohRun fs).md))

theorem ohMdCode_md (fs : List (GoString × GoString)) :
    (ohMdCode fs).md = some (ohFinalMd (ohRun fs).md) :=
  mdCodeOf_md _ _ (fun k h => ohRun_keys fs k h)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- **The server reads a head, as raw bytes** (see the file header). -/
theorem cli_read_rawHead (Svc : GrpcSvc GF) (cn : Nat) (k : w8) (q : List w8)
    (fs : List (GoString × GoString)) (hq : q.length < 2 ^ 32) (hp : parseBlock q = some fs) :
    protoPrefix (grpcCliP Svc) cn (clientPrefaceBytes ++ k :: (be32 q.length ++ q)) ⊢
      ⌜k :: (be32 q.length ++ q) = headFrame fs ∧ headOk fs ∧ headKeysLower fs⌝ ∗
        ∃ (κ : CallNames) (ent : GrpcSvcEntry GF), callHeadIs Svc cn fs κ ent := by
  unfold protoPrefix
  iintro (%h0 | ⟨%ext, %hext, #HP⟩)
  · exfalso
    simp [clientPrefaceBytes] at h0
  unfold grpcCliP
  icases HP with (%hpre | ⟨%fs0, %κ, %ent, %rest, ⟨%hW, %hok0, %hlow⟩, #Hh, -⟩)
  · exfalso
    have h1 := (hext.trans hpre).length_le
    simp only [List.length_append, List.length_cons] at h1
    omega
  subst hW
  obtain ⟨q0, hq0e, -, hq0, hp0⟩ := headerBlock_parse frameHead fs0 hok0
  have hh : k :: (be32 q.length ++ q) <+: headFrame fs0 ++ rest := by
    rw [List.append_assoc] at hext
    exact (List.prefix_append_right_inj _).1 hext
  rw [headFrame, hq0e] at hh
  obtain ⟨rfl, rfl⟩ := rawHead_prefix hq hq0 hh
  obtain rfl : fs = fs0 := Option.some.inj (hp.symm.trans hp0)
  isplitr
  · ipureintro
    exact ⟨by rw [headFrame, hq0e], hok0, hlow⟩
  · iexists κ, ent
    iexact Hh

/-- **The server reads a data frame, as raw bytes** (after the head and the data frames `A`): its
header is its body's, and the request it carries at its position. -/
theorem cli_read_rawData (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString))
    (A : List (List w8)) (hdr bs : List w8) (hok : headOk fs) (hA : ∀ b ∈ A, b.length < 2 ^ 32)
    (hh : hdr.length = 5) (hb : be32v (hdr.drop 1) = bs.length) :
    protoPrefix (grpcCliP Svc) cn
        (clientPrefaceBytes ++ headFrame fs ++ ((A.map dataFrame).flatten ++ frameData :: (hdr ++ bs))) ⊢
      ⌜hdr = grpcMsgHdr bs ∧ bs.length < 2 ^ 32⌝ ∗
        ∃ (κ : CallNames) (ent : GrpcSvcEntry GF), callHeadIs Svc cn fs κ ent ∗
          ∃ m : ent.wq.M, upAt (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s A.length m ∗
            ⌜protoEncodes ent.wq.ty (ent.wq.tree m) bs⌝ := by
  iintro #H
  icases cli_read_core Svc cn fs _ hok $$ H with ⟨%κ, %ent, %rest, #Hh, #Hf, %hY, -⟩
  unfold cliFramesOk
  icases Hf with ⟨%ds, %c, %x, ⟨%hr, %hds, %hx⟩, #Hds, #Hc⟩
  ihave %hc := cl_ctl_cases c _ $$ Hc
  obtain ⟨h1, h2, D, hD⟩ := rawData_prefix hdr bs hh hb A ds c x hA hds hc hx (hY.trans hr)
  have hlk : ds[A.length]? = some bs := by rw [← hD]; simp
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iexists κ, ent
  iframe Hh
  iapply BigSepL.bigSepL_lookup hlk $$ Hds

/-- **What the server may read next after the head** (its data frames `A`, then its close `c` and
cancel `x`, each possibly empty): a data frame or a close only when neither was read, a cancel only
when none was. -/
theorem cli_read_next (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString))
    (A : List (List w8)) (c x : List w8) (k : w8) (hok : headOk fs) (hA : ∀ b ∈ A, b.length < 2 ^ 32)
    (hc : c = [] ∨ c = closeFrame) (hx : x = [] ∨ x = cancelFrame) :
    protoPrefix (grpcCliP Svc) cn
        (clientPrefaceBytes ++ headFrame fs ++ ((A.map dataFrame).flatten ++ c ++ x ++ [k])) ⊢
      ⌜((k = frameData ∨ k = frameClose) → c = [] ∧ x = []) ∧ (k = frameCancel → x = [])⌝ := by
  iintro #H
  icases cli_read_core Svc cn fs _ hok $$ H with ⟨%κ, %ent, %rest, -, #Hf, %hY, -⟩
  unfold cliFramesOk
  icases Hf with ⟨%ds, %c', %x', ⟨%hr, %hds, %hx'⟩, -, #Hc⟩
  ihave %hc' := cl_ctl_cases c' _ $$ Hc
  ipureintro
  exact next_kind_ok k A ds c x c' x' [] hA hds hc hx hc' hx' (hY.trans hr)

/-! ## The stream's queue and state, as `HandleStreams` keeps them -/

/-- **A data item at the position `j`** of a dispatched stream's queue: no error, a request of the
call's up queue at `j` (`upAt`) encoded as the body `bs`, the item's header `bs`'s, and its data `bs`
(or `nil`, over the receive limit `mx`). -/
def srvDataItemOk (κ : CallNames) (Wq : ProtoWire) (mx : w64) (j : Nat)
    (it : google_golang_org.grpc.recvMsg) : IProp GF :=
  iprop(⌜it.err' = interface.nil⌝ ∗ ∃ (m : Wq.M) (bs : List w8),
    upAt (Req := ProtoWire.msg (GF := GF) Wq) κ.s j m ∗
    ⌜protoEncodes Wq.ty (Wq.tree m) bs ∧ it.hdr'.arr = grpcMsgHdr bs⌝ ∗
    ((⌜(bs.length : Int) ≤ sint.Z mx⌝ ∗ it.data' ↦* bs) ∨
      ⌜sint.Z mx < bs.length ∧ it.data' = slice.nil⌝))

/-- **An end item at the position `j`**: `io.EOF`, the client's close after `j` requests (`upClosed`),
or an end error (`srvEndErr`: `closeStream`'s). -/
def srvEndItemOk (κ : CallNames) (Wq : ProtoWire) (j : Nat) (it : google_golang_org.grpc.recvMsg) :
    IProp GF :=
  iprop((globalAddr io.EOF ↦□ it.err' ∗ ∃ L : List Wq.M,
      upClosed (Req := ProtoWire.msg (GF := GF) Wq) κ.s L ∗ ⌜L.length = j⌝) ∨
    ⌜srvEndErr it.err'⌝)

/-- **The items from the position `j`** (the reader has put `c` data items): data items at their
positions, up to an end item, after which anything; with no end item, `c` is the position after
them. -/
def srvItemsOk (κ : CallNames) (Wq : ProtoWire) (mx : w64) :
    Nat → Nat → List google_golang_org.grpc.recvMsg → IProp GF
  | j, c, [] => iprop(⌜j = c⌝)
  | j, c, it :: rest => iprop((srvDataItemOk κ Wq mx j it ∗ srvItemsOk κ Wq mx (j + 1) c rest) ∨
      srvEndItemOk κ Wq j it)

/-- **A dispatched stream's queue and state ghost names**: the requests taken (`r`, halves: the queue's
meaning and the stream's receive side), the data items put (`c`, halves: the queue's meaning and the
reader), the stream done (`d`, in the state's meaning), the client's close queued (`rd`, halves: the
state's meaning and the reader). -/
structure SrvRecvNames where
  r : GName
  c : GName
  d : GName
  rd : GName

/-- **The queue's meaning** (`srvStreamHIE`'s `I`): the requests taken `k`, the data items put `c`, and
the items from `k` on. -/
def srvRecvI (κ : CallNames) (Wq : ProtoWire) (mx : w64) (γ : SrvRecvNames)
    (items : List google_golang_org.grpc.recvMsg) : IProp GF :=
  iprop(∃ k c : Nat, dghostVar γ.r (DFrac.own (1 : Qp).half) k ∗
    dghostVar γ.c (DFrac.own (1 : Qp).half) c ∗ srvItemsOk κ Wq mx k c items)

/-- `streamDone` for good once reached. -/
def srvStD (γ : SrvRecvNames) (st : w32) : IProp GF :=
  if st = W32 3 then dghostVar γ.d DFrac.discard true else dghostVar γ.d (DFrac.own 1) false

/-- **The state's meaning** (`srvStreamHIE`'s `E`): `streamDone` for good once reached (`srvStD`), and
`streamReadDone` only once the reader queued the client's close (`γ.rd`, the state's half). -/
def srvStE (γ : SrvRecvNames) (st : w32) : IProp GF :=
  iprop(srvStD γ st ∗ ∃ b : Bool, dghostVar γ.rd (DFrac.own (1 : Qp).half) b ∗ ⌜st = W32 2 → b = true⌝)

theorem srvItemsOk_snoc_data (κ : CallNames) (Wq : ProtoWire) (mx : w64)
    (it : google_golang_org.grpc.recvMsg) :
    ∀ (items : List google_golang_org.grpc.recvMsg) (j c : Nat),
      srvItemsOk (GF := GF) κ Wq mx j c items ∗ srvDataItemOk κ Wq mx c it ⊢
        srvItemsOk κ Wq mx j (c + 1) (items ++ [it])
  | [], j, c => by
    simp only [srvItemsOk, List.nil_append]
    iintro ⟨%h, Hd⟩
    subst h
    ileft
    iframe Hd
    ipureintro; rfl
  | it' :: rest, j, c => by
    simp only [srvItemsOk, List.cons_append]
    iintro ⟨(⟨Hd', Hr⟩ | He), Hd⟩
    · ileft
      iframe Hd'
      iapply srvItemsOk_snoc_data κ Wq mx it rest (j + 1) c $$ [Hr Hd]
      iframe Hr Hd
    · iright; iexact He

theorem srvItemsOk_snoc_end (κ : CallNames) (Wq : ProtoWire) (mx : w64)
    (it : google_golang_org.grpc.recvMsg) :
    ∀ (items : List google_golang_org.grpc.recvMsg) (j c : Nat),
      srvItemsOk (GF := GF) κ Wq mx j c items ∗ srvEndItemOk κ Wq c it ⊢
        srvItemsOk κ Wq mx j c (items ++ [it])
  | [], j, c => by
    simp only [srvItemsOk, List.nil_append]
    iintro ⟨%h, He⟩
    subst h
    iright; iexact He
  | it' :: rest, j, c => by
    simp only [srvItemsOk, List.cons_append]
    iintro ⟨(⟨Hd', Hr⟩ | He'), He⟩
    · ileft
      iframe Hd'
      iapply srvItemsOk_snoc_end κ Wq mx it rest (j + 1) c $$ [Hr He]
      iframe Hr He
    · iright; iexact He'

/-- **The reader puts a data item** at its count `n` (`recvQueue.put`'s `spec_q` update): the count
moves on. -/
theorem srvRecvI_put_data (κ : CallNames) (Wq : ProtoWire) (mx : w64) (γ : SrvRecvNames) (n : Nat)
    (it : google_golang_org.grpc.recvMsg) :
    dghostVar (GF := GF) γ.c (DFrac.own (1 : Qp).half) n ∗ srvDataItemOk κ Wq mx n it ⊢
      ∀ items, srvRecvI κ Wq mx γ items ={⊤}=∗ srvRecvI κ Wq mx γ (items ++ [it]) ∗
        dghostVar γ.c (DFrac.own (1 : Qp).half) (n + 1) := by
  iintro ⟨Hn, Hd⟩ %items HI
  unfold srvRecvI
  icases HI with ⟨%k, %c, Hr, Hc, Hi⟩
  icombine Hn Hc gives %hv
  obtain ⟨-, hnc⟩ := hv
  subst hnc
  imod dghostVar_update_halves (n + 1) γ.c n n $$ Hn Hc with ⟨Hn, Hc⟩
  imodintro
  isplitl [Hr Hc Hi Hd]
  · iexists k, n + 1
    iframe Hr Hc
    iapply srvItemsOk_snoc_data κ Wq mx it items k n $$ [Hi Hd]
    iframe Hi Hd
  · iexact Hn

/-- **The reader puts the client's close** (`io.EOF`) at its count `n`. -/
theorem srvRecvI_put_end (κ : CallNames) (Wq : ProtoWire) (mx : w64) (γ : SrvRecvNames) (n : Nat)
    (it : google_golang_org.grpc.recvMsg) :
    dghostVar (GF := GF) γ.c (DFrac.own (1 : Qp).half) n ∗ srvEndItemOk κ Wq n it ⊢
      ∀ items, srvRecvI κ Wq mx γ items ={⊤}=∗ srvRecvI κ Wq mx γ (items ++ [it]) ∗
        dghostVar γ.c (DFrac.own (1 : Qp).half) n := by
  iintro ⟨Hn, He⟩ %items HI
  unfold srvRecvI
  icases HI with ⟨%k, %c, Hr, Hc, Hi⟩
  icombine Hn Hc gives %hv
  obtain ⟨-, hnc⟩ := hv
  subst hnc
  imodintro
  isplitl [Hr Hc Hi He]
  · iexists k, n
    iframe Hr Hc
    iapply srvItemsOk_snoc_end κ Wq mx it items k n $$ [Hi He]
    iframe Hi He
  · iexact Hn

/-- **`closeStream`'s law** at these meanings (`operateHeaders`' premise): from a state other than
`streamDone`, the state done for good, and an end error queued. -/
theorem srvRecvI_close_law (κ : CallNames) (Wq : ProtoWire) (mx : w64) (γ : SrvRecvNames) :
    ⊢ □ (∀ (st : w32) (err : GoInterface), ⌜st ≠ W32 3 ∧ srvEndErr err⌝ -∗ srvStE (GF := GF) γ st ={⊤}=∗
        srvStE γ (W32 3) ∗ ∀ items, srvRecvI κ Wq mx γ items ={⊤}=∗
          srvRecvI κ Wq mx γ (items ++ [endItem err])) := by
  iintro !>
  iintro %st %err ⟨%hst, %herr⟩ HE
  unfold srvStE
  icases HE with ⟨HE, %b, Hb, -⟩
  unfold srvStD
  simp only [hst, ↓reduceIte]
  imod dghostVar_update true γ.d false $$ HE with HE
  imod dghostVar_persist γ.d 1 true $$ HE with HE
  imodintro
  isplitl [HE Hb]
  · iframe HE
    iexists b
    iframe Hb
    ipureintro; intro h; exact absurd h (by decide)
  iintro %items HI
  unfold srvRecvI
  icases HI with ⟨%k, %c, Hr, Hc, Hi⟩
  imodintro
  iexists k, c
  iframe Hr Hc
  iapply srvItemsOk_snoc_end κ Wq mx (endItem err) items k c $$ [Hi]
  iframe Hi
  unfold srvEndItemOk
  iright
  ipureintro; exact herr

/-- **The queue's and the state's meanings, fresh** (before `operateHeaders` makes the queue): the
queue empty, the state `streamActive`, and the two counters' other halves at `0`. -/
theorem srvRecv_alloc (κ : CallNames) (Wq : ProtoWire) (mx : w64) :
    ⊢ |==> ∃ γ : SrvRecvNames, srvRecvI (GF := GF) κ Wq mx γ [] ∗ srvStE γ (W32 0) ∗
      dghostVar γ.r (DFrac.own (1 : Qp).half) 0 ∗ dghostVar γ.c (DFrac.own (1 : Qp).half) 0 ∗
      dghostVar γ.rd (DFrac.own (1 : Qp).half) false := by
  imod dghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γr, Hr⟩
  imod dghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γc, Hc⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%γd, Hd⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%γrd, Hrd⟩
  iexists ⟨γr, γc, γd, γrd⟩
  icases (cl_dgv_halves γr (0 : Nat)).1 $$ Hr with ⟨Hr1, Hr2⟩
  icases (cl_dgv_halves γc (0 : Nat)).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases (cl_dgv_halves γrd false).1 $$ Hrd with ⟨Hrd1, Hrd2⟩
  imodintro
  iframe Hr2 Hc2 Hrd2
  isplitl [Hr1 Hc1]
  · unfold srvRecvI
    iexists 0, 0
    iframe Hr1 Hc1
    simp only [srvItemsOk]
    itrivial
  · unfold srvStE srvStD
    simp only [show W32 0 ≠ W32 3 by decide, ↓reduceIte]
    iframe Hd
    iexists false
    iframe Hrd1
    ipureintro; intro h; exact absurd h (by decide)

/-- `streamDone` stays: a state other than it is not after it. -/
theorem srvStE_done (γ : SrvRecvNames) (st : w32) :
    srvStE (GF := GF) γ st ∗ dghostVar γ.d DFrac.discard true ⊢ ⌜st = W32 3⌝ := by
  unfold srvStE srvStD
  by_cases h : st = W32 3
  · iintro -; ipureintro; exact h
  · simp only [h, ↓reduceIte]
    iintro ⟨⟨H1, -⟩, H2⟩
    icases dghostVar_agree γ.d false (DFrac.own 1) true DFrac.discard $$ H1 H2 with %h
    cases h

/-- `streamDone`'s witness. -/
theorem srvStE_done_lb (γ : SrvRecvNames) :
    srvStE (GF := GF) γ (W32 3) ⊢ dghostVar γ.d DFrac.discard true ∗ srvStE γ (W32 3) := by
  unfold srvStE srvStD
  simp only [↓reduceIte]
  iintro ⟨#H, Hrd⟩
  iframe H Hrd

/-- `streamReadDone` only after the reader queued the client's close. -/
theorem srvStE_readDone (γ : SrvRecvNames) (st : w32) (b : Bool) (hst : st = W32 2) :
    srvStE (GF := GF) γ st ∗ dghostVar γ.rd (DFrac.own (1 : Qp).half) b ⊢ ⌜b = true⌝ := by
  unfold srvStE
  iintro ⟨⟨-, %b', Hb', %hb'⟩, Hb⟩
  icombine Hb Hb' gives %h
  obtain ⟨-, rfl⟩ := h
  ipureintro; exact hb' hst

/-- **The reader queues the client's close** from `streamActive`: the state `streamReadDone`, both
halves of `γ.rd` at `true`. -/
theorem srvStE_setReadDone (γ : SrvRecvNames) (b : Bool) :
    srvStE (GF := GF) γ (W32 0) ∗ dghostVar γ.rd (DFrac.own (1 : Qp).half) b ⊢
      |={⊤}=> srvStE γ (W32 2) ∗ dghostVar γ.rd (DFrac.own (1 : Qp).half) true := by
  unfold srvStE srvStD
  simp only [show W32 0 ≠ W32 3 by decide, show W32 2 ≠ W32 3 by decide, ↓reduceIte]
  iintro ⟨⟨HD, %b', Hb', -⟩, Hb⟩
  imod dghostVar_update_halves true γ.rd b' b $$ Hb' Hb with ⟨Hb', Hb⟩
  imodintro
  iframe HD
  isplitl [Hb']
  · iexists true
    iframe Hb'
    ipureintro; intro _; rfl
  · iexact Hb

/-! ## The dispatch -/

/-- The server's share of a call without its right to dispatch: what the handler keeps. -/
def callSrvRest (κ : CallNames) (P : CallParams GF) : IProp GF :=
  iprop(srvRecvTok (Req := P.req) κ.s [] ∗ srvSendTok (Rep := P.rep) κ.s [] ∗ streamAuxTok κ.s ∗
    callEndTok κ)

/-- **Dispatch a claimed attempt** (`HandleStreams`, once `operateHeaders` dispatched the stream): the
call dispatched at the server's final metadata (`streamDispIs`, by the deposit's metadata fact and
`ohRun_fieldsMd`), and the rest of the deposit. -/
theorem srv_dispatch (ent : GrpcSvcEntry GF) (fs : List (GoString × GoString)) (κ : CallNames)
    (a : GoString) (P : CallParams GF) (he : (ohRun fs).herr = false) (hp : (ohRun fs).perr = false) :
    callDeposit ent fs κ a P ∗ £ 1 ⊢ |={⊤}=>
      callInv κ P ∗ callFacts ent κ a P ∗ callSrvRest κ P ∗
      streamDispIs (GF := GF) κ.s a (some (ohFinalMd (ohRun fs).md)) ∗
      □ P.Md a (some (ohFinalMd (ohRun fs).md)) := by
  iintro ⟨HD, Hlc⟩
  unfold callDeposit callSrvShare
  icases HD with ⟨⟨Hr, Hs, Hx, Hm, He⟩, #Hi, #HMd, Hf⟩
  ihave #HP := HMd $$ %(some (ohFinalMd (ohRun fs).md)) %(ohRun_fieldsMd fs he hp)
  have hc := ohMdCode_md fs
  ihave #HP' : □ P.Md a (ohMdCode fs).md $$ [HP]
  · rw [hc]; iexact HP
  imod call_dispatch ⊤ κ P (by simp) a (ohMdCode fs) $$ Hi Hm HP' Hlc with #Hd
  rw [hc] at *
  imodintro
  iframe Hi Hf HP Hd
  unfold callSrvRest
  iframe Hr Hs Hx He

/-- **What `HandleStreams` gives its callback for the dispatched stream `s`** of the served connection
`t` (whose `ctx` the stream's context was made of): the head `fs` (its checks passed, `ohDispOk`), the
call `κ` it opened on the connection (`callKeyOf`), dispatched to `a` at the server's final metadata
(`streamDispIs`, the call's metadata fact there), the stream's handle at the queue's and state's
meanings `HandleStreams` keeps (`srvRecvI`, `srvStE`), its other fields and context
(`srvStreamOwn`), the receive side's half of the requests taken (`γq.r`, at `0`), and the call's
invariant, facts and the server's share of it but the right to dispatch (`callSrvRest`). -/
def srvDispatched (Svc : GrpcSvc GF) (sc : SrvConn) (t s : Loc) (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ (fs : List (GoString × GoString)) (κ : CallNames) (α : AttNames) (ent : GrpcSvcEntry GF)
      (a : GoString) (P : CallParams GF) (γq : SrvRecvNames),
    ⌜ohDispOk (ohRun fs) ∧ headKeysLower fs⌝ ∗ callKeyOf Svc sc.cn fs κ α ent ∗
    srvStreamHIE s (srvRecvI κ ent.wq sc.maxRecv γq) (srvStE γq) ∗ srvStreamOwn s t ctx (ohRun fs) ∗
    dghostVar γq.r (DFrac.own (1 : Qp).half) 0 ∗
    callInv κ P ∗ callFacts ent κ a P ∗ callSrvRest κ P ∗
    streamDispIs (GF := GF) κ.s a (some (ohFinalMd (ohRun fs).md)) ∗
    □ P.Md a (some (ohFinalMd (ohRun fs).md)))

end defs

end EtcdGrove
end Perennial
