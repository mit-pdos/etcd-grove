/-
zerolog's specs (`Spec.lean`'s class `Hyps`; until dsv-fix4 a premise of rabia's statement)
**hold**, from the per-function proofs (`Logger__*.lean`,
`Event__*.lean`, `ParseLevel.lean`, `SetGlobalLevel.lean`, `New.lean`; since dsv-retire-3 the five
level methods, `Str`, (since 2026-12-23) `Bool`, `Int`, `Uint32`, `Float64`, `Msg`, `ParseLevel`, `SetGlobalLevel` and `New` are proved, the level methods over
`Str`'s proof), the event token the fixed `eventTok`
(`EventTok.lean`), the logger fact `loggerOk` (`Spec.lean`, fixed since dsv-fix6). A linking module: rabia's top-level proof discharges the former premise with
`hyps_holds`.
-/
module

public import Rabia.Proof.github_com.rs.zerolog.Logger__Trace
public import Rabia.Proof.github_com.rs.zerolog.Logger__Debug
public import Rabia.Proof.github_com.rs.zerolog.Logger__Info
public import Rabia.Proof.github_com.rs.zerolog.Logger__Warn
public import Rabia.Proof.github_com.rs.zerolog.Logger__Error
public import Rabia.Proof.github_com.rs.zerolog.Event__Str
public import Rabia.Proof.github_com.rs.zerolog.Event__Int
public import Rabia.Proof.github_com.rs.zerolog.Event__Uint32
public import Rabia.Proof.github_com.rs.zerolog.Event__Bool
public import Rabia.Proof.github_com.rs.zerolog.Event__Float64
public import Rabia.Proof.github_com.rs.zerolog.Event__Msg
public import Rabia.Proof.github_com.rs.zerolog.ParseLevel
public import Rabia.Proof.github_com.rs.zerolog.SetGlobalLevel
public import Rabia.Proof.github_com.rs.zerolog.New
public import Perennial.Proof.unicode.utf8.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.sync.Link
public import Proof.strconv.AppendInt
public import Proof.strconv.AppendUint

@[expose] public section

noncomputable section

namespace Perennial.github_com.rs.zerolog

open Iris Iris.BI

section holds
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.rs.zerolog.Assumptions]

/-- **`zerolog.Hyps` holds** (a theorem, not an instance): the file header. -/
theorem hyps_holds : Hyps GF := by
  refine ⟨⟨eventTok, ?_⟩, ParseLevel.wp_proofWarn, SetGlobalLevel.wp_proof, New.wp_proof⟩
  refine ⟨?_, Event.Str.wp_proof unicode.utf8.wp_DecodeRuneInString, Event.Int.wp_proof unicode.utf8.wp_DecodeRuneInString EtcdGrove.strconv.AppendInt.wp_proof,
    Event.Uint32.wp_proof unicode.utf8.wp_DecodeRuneInString EtcdGrove.strconv.AppendUint.wp_proof,
    Event.Bool.wp_proof unicode.utf8.wp_DecodeRuneInString strconv.wp_AppendBool, 
    Event.Float64.wp_proof unicode.utf8.wp_DecodeRuneInString math.wp_IsNaN math.wp_IsInf strconv.wp_AppendFloat,
    Event.Msg.wp_proof unicode.utf8.wp_DecodeRuneInString sync.Pool.wp_Put⟩
  have wp_Str := Event.Str.wp_proof (GF := GF) unicode.utf8.wp_DecodeRuneInString
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Logger.Trace.wp_proof wp_Str
  · exact Logger.Debug.wp_proof wp_Str
  · exact Logger.Info.wp_proof wp_Str
  · exact Logger.Warn.wp_proof wp_Str
  · exact Logger.Error.wp_proof wp_Str

end holds

end Perennial.github_com.rs.zerolog
