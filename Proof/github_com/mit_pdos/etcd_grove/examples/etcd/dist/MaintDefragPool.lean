/- Defragment uses the live backend reader also used by the version
route, in addition to the ordinary gRPC run loans. The handler has
levels 0 to 4 available below the top level reserved by handlersWG. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Unary counterpart of the stream's use of level 4. All four loans
share the one later credit supplied for the call. -/
private theorem grpcRunOkMd_of_four_pools {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep) (R₁ R₂ R₃ R₄ : IProp GF)
    (N₁ N₂ N₃ N₄ : Namespace) (γ₁ γ₂ γ₃ γ₄ : GName) (HT : 6 ≤ threadBound GF) :
    □ grpcMethodOkMd mh srv ics iprop(levelTok 0 ∗ R₁ ∗ R₂ ∗ R₃ ∗ R₄) Spec ∗
      threadPool.isThreadPoolL N₁ 1 γ₁ R₁ ∗ threadPool.isThreadPoolL N₂ 2 γ₂ R₂ ∗
      threadPool.isThreadPoolL N₃ 3 γ₃ R₃ ∗ threadPool.isThreadPoolL N₄ 4 γ₄ R₄ ⊢
    grpcRunOkMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hp1, #Hp2, #Hp3, #Hp4⟩
  iunfold grpcMethodOkMd at Hm
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Htok, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  icases (threadTokBelowTop_levels01234 (GF := GF) HT).1 $$ Htok with ⟨H0, H1, H2, H3, H4, H5⟩
  imod threadPool.borrowL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 H1] with ⟨HR1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 H2] with ⟨HR2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 H3] with ⟨HR3, Hl3⟩
  · iframe; iframe #
  imod threadPool.borrowL N₄ 4 γ₄ R₄ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp4 H4] with ⟨HR4, Hl4⟩
  · iframe; iframe #
  ihave HR : iprop(▷ (R₁ ∗ R₂ ∗ R₃ ∗ R₄)) $$ [HR1 HR2 HR3 HR4]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HR with HR
  iapply wp_fupd
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [H0 HR Hctx Hrc Hd Hch HSpec]
  · iframe
  inext
  iintro %resp %err ⟨⟨H0, HB1, HB2, HB3, HB4⟩, Hok, Herr, Hsrv⟩
  imod threadPool.giveBackL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 Hl1 HB1] with H1
  · iframe; iframe #
  imod threadPool.giveBackL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 HB2] with H2
  · iframe; iframe #
  imod threadPool.giveBackL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 HB3] with H3
  · iframe; iframe #
  imod threadPool.giveBackL N₄ 4 γ₄ R₄ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp4 Hl4 HB4] with H4
  · iframe; iframe #
  imodintro
  iapply HΨ
  unfold callerSupplied
  iframe
  iapply (threadTokBelowTop_levels01234 (GF := GF) HT).2
  iframe


variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- What `Defragment` and `Status` lend the server's calls besides the header's revision resource `A.revR` (which
has the level 0 they need): a reader slot of `bemu` at the server's backend (the version pool's) and a share of the
live flag. -/
abbrev defragCall (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false)

abbrev defragBundle (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(levelTok 0 ∗ srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
    (srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) ∗ defragCall s E)

theorem defragRunOk_of_pools {Req Rep : ProtoMsg GF} (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep)
    (HL : srvLevels (GF := GF)) :
    □ grpcMethodOkMd mh srv ics (defragBundle s E γr) Spec ∗ srvRevokeBuilt s E ∗
      srvRunPool s E γr ∗ srvVerPool s E ⊢
    grpcRunOkMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hb, #Hr, #Hv⟩
  ihave ⟨%γ₁, %γ₂, #H1, #H2⟩ := srvRevokeBuilt_runPools s E $$ Hb
  iunfold srvRunPool at Hr
  icases Hr with ⟨%γ₃, #H3⟩
  iunfold srvVerPool at Hv
  icases Hv with ⟨%γ₄, %γg, -, #H4⟩
  have hb1 : iprop(levelTok 0 ∗ srvLgReader (GF := GF) s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
      (srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) ∗ (defragCall s E ∗ srvWgReaderAt s γg)) ⊢
      iprop(defragBundle s E γr ∗ srvWgReaderAt s γg) := by
    iintro ⟨H0, H1, H2, H3, H4, H5⟩
    unfold defragBundle
    iframe
  have hb2 : iprop(defragBundle s E γr ∗ srvWgReaderAt s γg) ⊢
      iprop(levelTok 0 ∗ srvLgReader (GF := GF) s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
      (srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) ∗ (defragCall s E ∗ srvWgReaderAt s γg)) := by
    unfold defragBundle
    iintro ⟨⟨H0, H1, H2, H3, H4⟩, H5⟩
    iframe
  ihave #Hm' := grpcMethodOkMd_slot _ _ _ _ _ _ _ hb1 hb2 $$ Hm
  iapply (grpcRunOkMd_of_four_pools mh srv ics Spec _ _ _ _
    raftPoolN srvRevokeInnerN srvRunN srvVerN γ₁ γ₂ γ₃ γ₄
    (by have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega))
  iframe #

end Perennial.EtcdGrove.CorruptionCheck

end
