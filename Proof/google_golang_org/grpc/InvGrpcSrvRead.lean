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
