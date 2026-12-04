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

end defs

end EtcdGrove
end Perennial
