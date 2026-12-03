/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelMergeFrom.lean`: the source's frozen sender
copied if non-zero; each frozen message merged into a new one (`ClientBatch_SingleMessage.PbModelMergeFrom`),
appended (the loop keeps the batch merged with the source's first `j` messages, as `ConfChangeV2`'s,
`ConfChangeV2__PbModelMergeFrom.lean`); the id copied if non-empty; the unknown fields appended.
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelMergeFrom
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

theorem cbMergeC_take_succ (c : CbC) (se : w64) (tms : List CbSingleC) (j : Nat) (s : CbSingleC)
    (h : tms[j]? = some s) :
    (cbMergeC c ⟨se, tms.take (j + 1), [], []⟩) =
      { cbMergeC c ⟨se, tms.take j, [], []⟩ with
        msgs := (cbMergeC c ⟨se, tms.take j, [], []⟩).msgs ++ [s] } := by
  simp [cbMergeC, List.take_add_one, h]

set_option goose.wp.extras true

set_option maxHeartbeats 8000000 in
theorem raxos.proto.client.ClientBatch.PbModelMergeFrom.wp_proof
    (wp_MergeS : raxos.proto.client.ClientBatch_SingleMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l src c t
  wp_start as ⟨Hst, #Hro⟩
  iunfold cbDecSt at Hst
  icases Hst with ⟨%v, %ps, Hl, %Hv, Hms, Hmscap, Hss, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  iunfold cbRoC at Hro
  icases Hro with ⟨%sms, %sps, %Hsnn, #HS, #HM, #HMs, #Hsss, #HI, #Hpb, %Hlv, #Hpkg⟩
  iunfold cbHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hsss
  ihave %Hsl := ownSlice_len _ _ _ $$ HMs
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  (try wp_auto)
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  simp only [decide_eq_false Hsnn]
  (try wp_auto)
  rcases t with ⟨tse, tms, tid, tu⟩
  simp only at Hll Hul Hlv ⊢
  -- `Sender`: the state before the loop
  ihave Hst0 : cbDecSt (GF := GF) l (cbMergeC c ⟨tse, tms.take 0, [], []⟩) $$ [Hl Hms Hmscap Hss Hu Hucap]
  · sorry
  sorry

end proof

end Perennial
