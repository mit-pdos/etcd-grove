/- W06. Allocate the restart's persistent identity at the actual X04 store. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-B, I-R. The restart uses the ID prefix in the born store's persistent
handle. The linear view half stays with the caller for the bootstrap walk. -/
theorem restart_prefix (L : GooseLocalGS etcdDistGF) (γd γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (member c d bl i a).CodeD L γd γf ⊢ idPfxInv c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  show CodeDBc (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (codeLbStar c d i a L γf) ⊢ _
  unfold CodeDBc dataStoreB dataHandB restHB
  iintro ⟨%g, ⟨-, -, ⟨⟨-, -, #Hpfx, -⟩, -⟩, -⟩, -⟩
  iExactEq Hpfx; rfl

/-- I-R, I-M, I-B. Bind the member's persistent facts and an empty storage
registry at the same names as the two store handles. Only the incarnation's
persistent key fact is needed here. The server allocates its own running
incarnation in memberRestartFacts_alloc. -/
theorem restart_identity {au : Bool} {lm : lease.Mode} (L : GooseLocalGS etcdDistGF) (x : DiskImage) (E : CoPset)
    (hs : Robust.MemberDiskI.StartOk c d bl au lm) (HE : (↑idClusterN : CoPset) ⊆ E)
    (hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hnr : lm ≠ .revocable := by decide) (hexp : lm = .mono → lease.leasesNoExpiry := by intro h; cases h) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i a
    etcdstart.clusterFacts c.γ c.γk c.issued c.cnt c.wn c.fs c.gen ∗ codeImg R L (.image x) ⊢
      |={E}=> ∃ (γw γd γf r : GName) (ρ : ReqNames),
        ⌜kvCongr ρ.rd.kv c.γk ∧ ρ.ids.gen = c.γk.ids.gen ∧ ρ.rd.kv.hist = c.γk.hist⌝ ∗
        memberRestartFacts { c.γ with reg := r } ρ (memberIdD d i) (au := au) (lm := lm) ∗
        (letI : MemStorReg etcdDistGF := ⟨r⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
        R.CodeW L γw γf ∗ R.CodeD L γd γf ∗ R.CodeR L γw (.image x) ∗ memberReceipt R L γw γd := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  obtain ⟨Hcok, -⟩ := hs
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [codeImg]
  iintro ⟨#Hcf, %γw, %γd, %γf, HW, HD, HR, Hrcpt⟩
  icases (BI.persistent_entails_left (restart_prefix c d bl i a L γd γf)) $$ HD with ⟨HD, #Hpi0⟩
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl0, #Hcl0, #H00, #Hpm0, #Hrc0, #Hkv0, -⟩
  imod ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec) with ⟨%γr, Hreg⟩
  imod (mono_list_own_alloc (GF := etcdDistGF) ([[], []] : mvcc.Log)) with ⟨%slog, -, -⟩
  imod (idIncarnation_alloc (GF := etcdDistGF) _ _ _ _ _ srvFloorFacts (idPfxOf (W16 (uint.Z (memberIdD d i))))
    slog E HE hpok) $$ Hcl0 with ⟨%inc, Hkey, Hwt0, #Hkf0⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := w64) (V := mvcc.Log)) with ⟨%cok, -⟩
  ihave #Hkvr : kvInv ⟨{ c.γ with reg := γr }, [], W64 0⟩ c.γk $$ []
  · iapply (kvInv_reg c.γ γr c.γk); iexact Hkv0
  ihave #Hclk : idClusterInv c.γk.ids.issued c.cnt c.γk.ids.wn c.γk.ids.fs c.γk.ids.gen srvFloorFacts $$ []
  · rw [hiss, hwn, hfs, hgen]; iexact Hcl0
  ihave #Hpik : idPfxInv c.γk.ids.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) $$ []
  · rw [hgen]; iexact Hpi0
  ihave #Hkfk : idKeyFactAt c.γk.ids.fs (idPfxOf (W16 (uint.Z (memberIdD d i))), inc) slog $$ []
  · rw [hfs]; iexact Hkf0
  ihave #H0k : idNoZero c.γk.ids $$ []
  · iunfold idNoZero; rw [hiss]; iexact H00
  imod (srvMemberBoot_allocK_hist (GF := etcdDistGF) { c.γ with reg := γr } c.cnt c.γk (memberIdD d i) cok slog inc
    (fun h => by rw [hklg] at h; exact (hnr h).elim) hpo) $$ Hkvr Hclk Hpik Hkfk H0k Hkey [Hwt0]
    with ⟨%ρ, %Hρ, #Hkvρ, Hrdn, Hlw, Hmem⟩
  · rw [hwn]; iexact Hwt0
  obtain ⟨Hρ, hhist⟩ := Hρ
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hrl', hcr', hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  icases idutil.idMember_elim ρ.ids slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hsh, Hwt⟩
  -- raft's names, the cluster's rows at them
  have hγ : ρ.rd.raft.raft = { c.γ with reg := γr } := by rw [hraft]
  ihave #Hsrl : srvRaftLogInv ρ.rd.raft $$ []
  · rw [hraft]; iapply (srvRaftLogInv_reg c.γ γr); iexact Hsrl0
  ihave #Hpmint : srvPropMint ρ.rd.raft ρ.ids $$ []
  · rw [hraft, ← srvPropMint_congr _ c.γk.ids ρ.ids (by rw [hiss'])]
    iapply (srvPropMint_reg c.γ γr c.γk.ids); iexact Hpm0
  ihave #Hrdctx : srvRdCtxInv ρ.rd.raft ρ.ids.issued $$ []
  · rw [hraft, hiss', hiss]; iapply (srvRdCtxInv_reg c.γ γr c.issued); iexact Hrc0
  imodintro
  iexists γw, γd, γf, γr, ρ
  iframe HW HD HR Hrcpt
  isplitr
  · ipureintro; exact ⟨hcg, hgen', hhist⟩
  isplitl []
  · iunfold memberRestartFacts
    isplitr
    · ipureintro
      refine ⟨hraft, hc0'.trans hc0, hch'.trans hch, hlog'.trans hlog, hpfx, ?_, hau'.trans hcau,
        memberLtOk_of_kvCongr hcg hlt⟩
      rw [hklg', hklg]
      cases lm with
      | none => exact lease.runCfg_none
      | mono => exact lease.runCfg_mono (hexp rfl)
      | revocable => exact (hnr rfl).elim
    isplitr
    · ipureintro; exact hns
    iframe Hsrl Hidc Hpfxi HNZ0 Hpmint Hrdctx
    isplitr
    · rw [hraft]; iexact Hkvρ
    iexists slog; iexact Hidk
  iExactEq Hreg; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
