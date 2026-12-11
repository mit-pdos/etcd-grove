/- Lean-first (no Rocq counterpart).

(M5, d4 hSC, 2026-12-11) scratch: the member's concrete data client.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.HSCFLent
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.KBnoneWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DataClWitness

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section m5
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- (M5, F9) **The member's unkeyed commit certificate**: some run's keyed certificate (`kbIC`). Read only through
`DataClF.at` (the carried payload's client), which no open steps: every open is at the run's key (`atK`, `ICk`). -/
def m5IC (L0 : GooseLocalGS etcdDistGF) (Dn S : backend.Data) : IProp etcdDistGF :=
  iprop(∃ c : bkImage.SrvCKey, bkImage.kbIC (hG := ⟨G, atCtx L0⟩) c Dn S)

/-- (M5, F9) **The member's unkeyed sync output**: some run's keyed output (`srvOutKc`). -/
def m5Out (L0 : GooseLocalGS etcdDistGF) (D : backend.Data) : IProp etcdDistGF :=
  iprop(∃ c : bkImage.SrvCKey, bkImage.srvOutKc (hG := ⟨G, atCtx L0⟩) c D)

/-- (M5, F9) **The member's data client** (`CompPKArgs.cl`): the lineage payload `kbRunClF` with the member's image
certificate `srvImageM C.γ` (the network's, P25: the snapshot directory and `Transport.Start` save under it). Built at
a generation `L0`; every field reads only the global ghost state, so the client is the same at every generation
(`m5Cl_gen`, `rfl`). -/
def m5Cl (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) : DataClF etcdDistGF :=
  bkImage.kbRunClF (hG := ⟨G, atCtx L0⟩) (srvImageM (hG := ⟨G, atCtx L0⟩) C.γ)
    (bkImage.srvImageM_timelessW (hG := ⟨G, atCtx L0⟩) C.γ) (m5IC L0) (m5Out L0)

/-- (M5) **The member's client is the same at every generation**. -/
theorem m5Cl_gen (L0 L1 : GooseLocalGS etcdDistGF) (C : MemberCl) : m5Cl L0 C = m5Cl L1 C := rfl

/-- (M5, F10) **The client's pre-birth class is the pre-images** (`hPCi` = `btfPreCreate_of_eq _ (m5Cl_preCreate …)`). -/
theorem m5Cl_preCreate (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) (γkb : GName) (κ : bkImage.SrvCKey) :
    ((m5Cl L0 C).atK γkb κ).C.preCreate = bkImage.bkPreImage := rfl

/-- (M5, F10) `hPCi` at the member's client, at any lineage and key. -/
theorem m5Cl_hPCi (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) (γkb : GName) (κ : bkImage.SrvCKey) :
    ∀ D, bkImage.bkPreImage D → ((m5Cl L0 C).atK γkb κ).C.preCreate D :=
  btfPreCreate_of_eq _ (m5Cl_preCreate L0 C γkb κ)

/-- (M5, P25/3d) **The client's image certificate is the call's network one** at every generation `L` and every call
`γ = { C.γ with reg := r }` (the registry is not read by the certificate). -/
theorem m5Cl_img (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (r : GName) :
    ∀ j D, (m5Cl L0 C).imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) { C.γ with reg := r } j D :=
  fun _ _ => rfl

/-- (M5) the client's index reader is `metaIdxOf` (`dataClAt`'s second conjunct). -/
theorem m5Cl_idx (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) :
    ∀ D, (m5Cl L0 C).idx D = uint.nat (bkImage.metaIdxOf D) := fun _ => rfl

/-- (M5, 3d/3a′) **The member's image rows at a restart** (`CompPKArgs.rows`): the empty storage registry at the
call's `γ.reg` (P-HSC 3a′, `hReg`) beside the rest `m5RowsR`. -/
def m5Rows (L : GooseLocalGS etcdDistGF) (RowsR : ImgRowsK etcdDistGF) : ImgRowsK etcdDistGF :=
  fun γ ρ id dd w => letI : MemStorReg etcdDistGF := ⟨γ.reg⟩; letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    iprop(memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ RowsR γ ρ id dd w)

/-- (M5, 3d/3a) **The rest of the rows**: the call's raft names are the member's up to the registry (the tie `γ` vs
`C.γ` of P-HSC 3a, `memBootR.law`'s `ρ.rd.raft = ⟨{ C.γ with reg := r }, …⟩`) and the restart's inputs `Rin` (3a). -/
def m5RowsR (C : MemberCl) (Rin : ImgRowsK etcdDistGF) : ImgRowsK etcdDistGF :=
  fun γ ρ id dd w => iprop(⌜γ = { C.γ with reg := γ.reg }⌝ ∗ Rin γ ρ id dd w)

/-- (M5, P-HSC 3a′) **`hReg` at the member's rows**. -/
theorem m5Rows_hReg (L : GooseLocalGS etcdDistGF) (RowsR : ImgRowsK etcdDistGF) :
    ∀ γ ρ id dd w, m5Rows L RowsR γ ρ id dd w ⊢ (letI : MemStorReg etcdDistGF := ⟨γ.reg⟩;
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      RowsR γ ρ id dd w :=
  fun _ _ _ _ _ => .rfl

/-- (M5, P-HSC 3d) **The image tie at `.crashed`, at the member's rows and client**. -/
theorem m5RowsR_hImg (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (Rin : ImgRowsK etcdDistGF) :
    ∀ γ ρ id dd w, m5RowsR C Rin γ ρ id dd w ⊢
      ⌜(∀ j D, (m5Cl L0 C).imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) γ j D) ∧
        ∀ D, (m5Cl L0 C).idx D = uint.nat (bkImage.metaIdxOf D)⌝ ∗ m5RowsR C Rin γ ρ id dd w := by
  intro γ ρ id dd w
  unfold m5RowsR
  iintro ⟨%hγ, H⟩
  isplitr
  · ipureintro
    refine ⟨fun j D => ?_, m5Cl_idx L0 C⟩
    rw [hγ]; exact m5Cl_img L0 L C γ.reg j D
  · iframe H; ipureintro; exact hγ

end m5
end Robust
end etcd_dist
end EtcdGrove
end Perennial
