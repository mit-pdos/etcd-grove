module

public import Proof.google_golang_org.protobuf.proto.UnmarshalWalRecord

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
open WalEnc WalFs

/-- Scratch (herr G3): on `recDecodeC bs = none` (the branch where the proof's Go call errs) the codec's `decRec`
is `none` too, so a deterministic error arm `walCodec.decRec bs = none` is provable. -/
theorem herr_scratch_decRec_none (bs : List w8) (hc : recDecodeC bs = none) : walCodec.decRec bs = none := by
  show recDecode bs = none
  unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl

end EtcdGrove
end Perennial
