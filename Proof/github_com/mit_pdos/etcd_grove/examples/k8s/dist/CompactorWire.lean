/- Lean-first (no Rocq counterpart).

# The compactor workload's wire and service (K12 S7 P2; DESIGN-K11-0 §4.1)

What crosses a compactor machine's connection (`remote.Report` at the orchestrator, `remote.Serve` at
the machine, `compactorCodec`):

* **The wire** `compWire`: an input is the machine's index `i : Nat`, the Go value an `int` interface
  holding `W64 i`, its bytes `enc`'s `Int`; an output is a list of model logs `o : List LogM`, the Go value
  a `[]comp.Log` interface whose slice holds (read-only) `Log` values each `logAt`-modelled by `o`'s
  element, and whose encoding fits; its bytes `logsBytes o` (`Int(len)`, then each log: `Int(len
  samples)`, each sample's `I64`, then `Stopped`, `Get1`, `Rev1`, `HasKey`, `Value`, `Get2`, `Rev2`).
  (Named `compWire`: `Wc` is `CmpInv`'s.)
* **The service** `compSvc` (a report): the far side is given nothing; it answers logs each `LogOk` (what
  `CheckLog` checks). As for the writer service (`etcd_dist_client.writerSvcG`), the global part
  `compSvcG` (the share's, `svcAddr`) has the bytes only, and a machine's `compSvc` its values; the two
  have the same protocols (`svcAddr_compSvc`, by `rfl`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.LogDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WriterCodecDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Net
open k8s_compactor
open etcd_dist_client (capped capped_len capped_of encStr_length)
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section pure
variable [GooseExts]

/-- A log's samples' bytes: each sample's `I64`. -/
def samplesBody (ss : List w64) : List w8 := ss.flatMap encU64

/-- A log's bytes (`compactorCodec`'s `EncOut`, one element). -/
def logBytes (l : LogM) : List w8 :=
  encU64 (W64 l.samples.length) ++ (samplesBody l.samples ++ (encU64 l.stopped ++ (encBool l.get1 ++
    (encU64 l.rev1 ++ (encBool l.hasKey ++ (encStr l.value ++ (encBool l.get2 ++ encU64 l.rev2)))))))

/-- The logs' elements' bytes. -/
def logsBody (ls : List LogM) : List w8 := ls.flatMap logBytes

/-- `compactorCodec`'s `EncOut` bytes: `Int(len(ls))`, then each log. -/
def logsBytes (ls : List LogM) : List w8 := encU64 (W64 ls.length) ++ logsBody ls

theorem samplesBody_length (ss : List w64) : (samplesBody ss).length = 8 * ss.length := by
  induction ss with
  | nil => rfl
  | cons x xs ih =>
    simp only [samplesBody, List.flatMap_cons, List.length_append, encU64_length, List.length_cons] at ih ⊢
    omega

theorem samplesBody_nil : samplesBody [] = [] := rfl

theorem samplesBody_snoc (ss : List w64) (x : w64) :
    samplesBody (ss ++ [x]) = samplesBody ss ++ encU64 x := by
  simp [samplesBody]

theorem samplesBody_take_succ (ss : List w64) (j : Nat) (x : w64) (h : ss[j]? = some x) :
    samplesBody (ss.take (j + 1)) = samplesBody (ss.take j) ++ encU64 x := by
  rw [List.take_add_one, h]
  exact samplesBody_snoc _ _

theorem logsBody_nil : logsBody [] = [] := rfl

theorem logsBody_snoc (ls : List LogM) (l : LogM) : logsBody (ls ++ [l]) = logsBody ls ++ logBytes l := by
  simp [logsBody]

/-- **A log `Sample` returns is short** (`LogOk` and `LogShape`: `10` samples, and `Value` empty or a
`FormatInt`, at most 66 bytes): at most 189 bytes. -/
theorem logBytes_length_le (l : LogM) (hok : k8s_compactor.LogOk l) (hsh : LogShape l) :
    (logBytes l).length ≤ 189 := by
  have hv : l.value.length ≤ 66 := by
    cases hk : l.hasKey
    · rw [hsh.2 hk]; simp
    · obtain ⟨c, hc, -⟩ := hok.2.2 hk
      rw [hc]; exact fmtInt_length_le _ _
  simp only [logBytes, List.length_append, encU64_length, samplesBody_length, encBool, List.length_singleton,
    encStr_length, hsh.1]
  omega

/-- Logs of that kind: at most 189 bytes each, after the 8 of their count. -/
theorem logsBytes_length_le (ls : List LogM) (h : ∀ l ∈ ls, k8s_compactor.LogOk l ∧ LogShape l) :
    (logsBytes ls).length ≤ 8 + 189 * ls.length := by
  have hb : ∀ ls : List LogM, (∀ l ∈ ls, k8s_compactor.LogOk l ∧ LogShape l) →
      (logsBody ls).length ≤ 189 * ls.length := by
    intro ls h
    induction ls with
    | nil => simp [logsBody]
    | cons x xs ih =>
      have hx := logBytes_length_le x (h x List.mem_cons_self).1 (h x List.mem_cons_self).2
      have := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
      simp only [logsBody, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
      omega
  have := hb ls h
  simp only [logsBytes, List.length_append, encU64_length]
  omega

/-- **`compWire.ovAt`'s byte bound** for logs `Sample` returned, fewer than `2^50` of them. -/
theorem logsBytes_length_lt (ls : List LogM) (h : ∀ l ∈ ls, k8s_compactor.LogOk l ∧ LogShape l)
    (hn : ls.length < 2 ^ 50) :
    (logsBytes ls).length < 2 ^ 63 := by
  have := logsBytes_length_le ls h
  omega

theorem logsBody_take_succ (ls : List LogM) (j : Nat) (l : LogM) (h : ls[j]? = some l) :
    logsBody (ls.take (j + 1)) = logsBody (ls.take j) ++ logBytes l := by
  rw [List.take_add_one, h]
  exact logsBody_snoc _ _

theorem logBytes_length (l : LogM) :
    (logBytes l).length = 8 + 8 * l.samples.length + 8 + 1 + 8 + 1 + (8 + l.value.length) + 1 + 8 := by
  simp only [logBytes, List.length_append, encU64_length, samplesBody_length, encStr_length, encBool]
  simp only [List.length_cons, List.length_nil]
  omega

theorem logBytes_pos (l : LogM) : 0 < (logBytes l).length := by
  rw [logBytes_length]; omega

theorem samplesBody_append_inj : ∀ (ss ts : List w64) {r r' : List w8}, ss.length = ts.length →
    samplesBody ss ++ r = samplesBody ts ++ r' → ss = ts ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa [samplesBody] using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: ys, _, _, hl, h => by
    simp only [samplesBody, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hx, h'⟩ := encU64_append_inj h
    obtain ⟨hs, hr⟩ := samplesBody_append_inj xs ys (by simpa using hl) h'
    exact ⟨by rw [hx, hs], hr⟩

/-- **A log is read back from its bytes**, whatever follows (its length fitting in 64 bits). -/
theorem logBytes_append_inj {l m : LogM} {r r' : List w8} (h : logBytes l ++ r = logBytes m ++ r')
    (hl : (logBytes l ++ r).length < 2 ^ 64) : l = m ∧ r = r' := by
  have hm : (logBytes m ++ r').length < 2 ^ 64 := by rw [← h]; exact hl
  simp only [List.length_append, logBytes_length] at hl hm
  simp only [logBytes, List.append_assoc] at h
  obtain ⟨hn, h⟩ := encU64_append_inj h
  have hlen : l.samples.length = m.samples.length := by
    have := congrArg (fun w : w64 => w.toNat) hn
    simp only [W64, BitVec.toNat_ofInt] at this
    omega
  obtain ⟨hs, h⟩ := samplesBody_append_inj _ _ hlen h
  obtain ⟨h1, h⟩ := encU64_append_inj h
  obtain ⟨h2, h⟩ := encBool_append_inj h
  obtain ⟨h3, h⟩ := encU64_append_inj h
  obtain ⟨h4, h⟩ := encBool_append_inj h
  obtain ⟨h5, h⟩ := encStr_append_inj h (by omega) (by omega)
  obtain ⟨h6, h⟩ := encBool_append_inj h
  obtain ⟨h7, h⟩ := encU64_append_inj h
  refine ⟨?_, h⟩
  cases l; cases m
  simp only at hs h1 h2 h3 h4 h5 h6 h7
  subst hs h1 h2 h3 h4 h5 h6 h7
  rfl

/-- **The logs' bytes determine the logs.** -/
theorem logsBody_inj : ∀ (ls ms : List LogM), logsBody ls = logsBody ms →
    (logsBody ls).length < 2 ^ 64 → ls = ms
  | [], [], _, _ => rfl
  | [], m :: ms, h, _ => by
    exfalso
    have := congrArg List.length h
    simp only [logsBody, List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at this
    have := logBytes_pos m
    omega
  | l :: ls, [], h, _ => by
    exfalso
    have := congrArg List.length h
    simp only [logsBody, List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at this
    have := logBytes_pos l
    omega
  | l :: ls, m :: ms, h, hl => by
    simp only [logsBody, List.flatMap_cons] at h hl
    obtain ⟨he, h'⟩ := logBytes_append_inj h hl
    have ih := logsBody_inj ls ms h' (by simp only [List.length_append] at hl; simp only [logsBody]; omega)
    rw [he, ih]

/-- **A decoding of the logs' wire bytes**: bytes read as a count and then the logs `ls`, and nothing
else, were the wire's bytes of `ls0` only if `ls` is `ls0` (whose bytes fit). -/
theorem logsBytes_dec {ls0 ls : List LogM} {n : w64}
    (h : capped (logsBytes ls0) = encU64 n ++ logsBody ls ++ []) :
    ls = ls0 ∧ (logsBytes ls0).length < 2 ^ 63 := by
  rw [List.append_nil] at h
  by_cases hl : (logsBytes ls0).length < 2 ^ 63
  · rw [capped_of _ hl, logsBytes] at h
    obtain ⟨-, h⟩ := encU64_append_inj h
    refine ⟨(logsBody_inj ls0 ls h ?_).symm, hl⟩
    unfold logsBytes at hl
    simp only [List.length_append] at hl
    omega
  · exfalso
    simp only [capped, hl, ↓reduceIte] at h
    have := congrArg List.length h
    simp only [List.length_nil, List.length_append, encU64_length] at this
    omega

/-! The decoder's side: `DecOut` reads each log's count `k` from the wire, which need not be its samples'
number unless the bytes are an encoding (`kmsBody`, `KOk`, `logsBytes_decK`). -/

/-- A log's bytes with the count `k` in place of its samples' number. -/
def logBytesK (k : w64) (l : LogM) : List w8 :=
  encU64 k ++ (samplesBody l.samples ++ (encU64 l.stopped ++ (encBool l.get1 ++
    (encU64 l.rev1 ++ (encBool l.hasKey ++ (encStr l.value ++ (encBool l.get2 ++ encU64 l.rev2)))))))

theorem logBytes_eq_K (l : LogM) : logBytes l = logBytesK (W64 l.samples.length) l := rfl

/-- The decoded logs' bytes, each with the count read. -/
def kmsBody (kms : List (w64 × LogM)) : List w8 := kms.flatMap (fun p => logBytesK p.1 p.2)

/-- What the decoder knows of a count it read: negative (the loop read nothing), or the samples' number. -/
def KOk (p : w64 × LogM) : Prop := sint.Z p.1 < 0 ∨ p.1 = W64 p.2.samples.length

theorem kmsBody_nil : kmsBody [] = [] := rfl

theorem kmsBody_snoc (kms : List (w64 × LogM)) (p : w64 × LogM) :
    kmsBody (kms ++ [p]) = kmsBody kms ++ logBytesK p.1 p.2 := by
  simp [kmsBody]

theorem logBytesK_length (k : w64) (l : LogM) : (logBytesK k l).length = (logBytes l).length := by
  simp only [logBytes, logBytesK, List.length_append, encU64_length]

theorem logBytesK_append_inj {k : w64} {l m : LogM} {r r' : List w8} (hk : KOk (k, l))
    (h : logBytes m ++ r = logBytesK k l ++ r') (hl : (logBytes m ++ r).length < 2 ^ 63) :
    m = l ∧ r = r' := by
  have hr : (logBytesK k l ++ r').length < 2 ^ 63 := by rw [← h]; exact hl
  have hm := hl
  rw [List.length_append, logBytes_length] at hm
  rw [List.length_append, logBytesK_length, logBytes_length] at hr
  have hn : W64 m.samples.length = k := by
    have h' := h
    simp only [logBytes, logBytesK, List.append_assoc] at h'
    exact (encU64_append_inj h').1
  have hkl : k = W64 l.samples.length := by
    rcases hk with hk | hk
    · exfalso; rw [← hn] at hk; simp only at hk; word
    · exact hk
  rw [hkl, ← logBytes_eq_K] at h
  exact logBytes_append_inj h (by omega)

theorem kmsBody_inj : ∀ (ms : List LogM) (kms : List (w64 × LogM)), (∀ p ∈ kms, KOk p) →
    logsBody ms = kmsBody kms → (logsBody ms).length < 2 ^ 63 → kms.map Prod.snd = ms
  | [], [], _, _, _ => rfl
  | [], p :: kms, _, h, _ => by
    exfalso
    have := congrArg List.length h
    simp only [logsBody, kmsBody, List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
      logBytesK_length] at this
    have := logBytes_pos p.2
    omega
  | m :: ms, [], _, h, _ => by
    exfalso
    have := congrArg List.length h
    simp only [logsBody, kmsBody, List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at this
    have := logBytes_pos m
    omega
  | m :: ms, p :: kms, hk, h, hl => by
    simp only [logsBody, kmsBody, List.flatMap_cons] at h hl
    obtain ⟨he, h'⟩ := logBytesK_append_inj (hk p List.mem_cons_self) h hl
    have ih := kmsBody_inj ms kms (fun q hq => hk q (List.mem_cons_of_mem _ hq)) h'
      (by simp only [List.length_append] at hl; simp only [logsBody]; omega)
    simp only [List.map_cons, he, ih]

/-- **A decoding of the logs' wire bytes** (`logsBytes_dec`'s, with the counts read). -/
theorem logsBytes_decK {ls0 : List LogM} {kms : List (w64 × LogM)} {n : w64}
    (h : capped (logsBytes ls0) = encU64 n ++ kmsBody kms ++ []) (hk : ∀ p ∈ kms, KOk p) :
    kms.map Prod.snd = ls0 ∧ (logsBytes ls0).length < 2 ^ 63 := by
  rw [List.append_nil] at h
  by_cases hl : (logsBytes ls0).length < 2 ^ 63
  · rw [capped_of _ hl, logsBytes] at h
    obtain ⟨-, h⟩ := encU64_append_inj h
    refine ⟨kmsBody_inj ls0 kms hk h ?_, hl⟩
    unfold logsBytes at hl
    simp only [List.length_append] at hl
    omega
  · exfalso
    simp only [capped, hl, ↓reduceIte] at h
    have := congrArg List.length h
    simp only [List.length_nil, List.length_append, encU64_length] at this
    omega

theorem encU64_len_lt (x : w64) : (encU64 x).length < 2 ^ 63 := by
  rw [encU64_length]; omega

instance LogM.countable : Pos.Countable LogM :=
  .ofInjective (fun l : LogM => Pos.Countable.encode
      (l.samples, l.stopped, l.get1, l.rev1, l.hasKey, l.value, l.get2, l.rev2))
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'; rfl)

end pure

section wireG
variable [GooseExts]
variable {GF : BundledGFunctors}

/-- **The compactor's wire as the service's global part sees it**: the bytes only (`svcAddr_compSvc`). -/
def compWireG : RWire GF Nat (List LogM) where
  ivAt _ _ := iprop(True)
  ovAt _ _ := iprop(True)
  ivAt_persistent _ _ := by infer_instance
  ovAt_persistent _ _ := by infer_instance
  encIn i := encU64 (W64 i)
  encOut o := capped (logsBytes o)
  encIn_len _ := encU64_len_lt _
  encOut_len _ := capped_len _

/-- **What a compactor machine answers**: logs each `LogOk`. -/
def compQ (_ : Nat) (o : List LogM) : IProp GF := iprop(⌜∀ l ∈ o, k8s_compactor.LogOk l⌝)

/-- **The compactor service, its global part** (the share's; see the file header). -/
abbrev compSvcG : RSvc GF Nat (List LogM) := reportSvc compWireG (fun _ => iprop(True)) compQ

end wireG

section wire
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **The compactor's wire** at a machine (see the file header). -/
def compWire : RWire GF Nat (List LogM) where
  ivAt x i := iprop(⌜x = interface.mkOk go.int #(W64 i)⌝)
  ovAt v o := iprop(∃ (sl : GoSlice) (vs : List github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log),
    ⌜v = interface.mkOk (go.GoType.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log.ty) #sl ∧
      (logsBytes o).length < 2 ^ 63⌝ ∗ sl ↦*□ vs ∗ [∗list] x; m ∈ vs; o, logAt x m)
  ivAt_persistent _ _ := by infer_instance
  ovAt_persistent _ _ := by infer_instance
  encIn i := encU64 (W64 i)
  encOut o := capped (logsBytes o)
  encIn_len _ := encU64_len_lt _
  encOut_len _ := capped_len _

/-- **The compactor service** at a machine: `compSvcG`'s bytes and update, with the machine's values. -/
abbrev compSvc : RSvc GF Nat (List LogM) := reportSvc compWire (fun _ => iprop(True)) compQ

/-- **A service's protocols read its bytes and update only**: the share's `svcAddr` at the global part
is the machine's at its values. -/
theorem svcAddr_compSvc [HasExt netExt] [π : NetProtoGS] [ρ : RemoteGS] (a : GoString) :
    svcAddr (Gg := hG.goose_globalGS) (compSvcG (GF := GF)) a =
      svcAddr (Gg := hG.goose_globalGS) (compSvc (hG := hG)) a := rfl

end wire

end k8s_dist
end EtcdGrove
end Perennial

end
