//go:build antithesischeck

package collector

// The live checker (package check, the Go transcription of HashicorpRaft.tla + RaftBinding.tla),
// once it is in the tree: build with -tags antithesischeck.

import (
	"fmt"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

// checkVerifier runs check.Checker on each line.
type checkVerifier struct {
	c *check.Checker
}

// NewChecker is the Verifier of the checker for the servers (their checker names), Nil = "",
// pre-vote as the run has it, snapshots on.
func NewChecker(servers []string, preVote bool) Verifier {
	return &checkVerifier{c: check.NewChecker(check.NewConfig(servers, "", preVote, true))}
}

func (v *checkVerifier) Line(line []byte) (ok bool, msg string) {
	ev, err := ndjson.Parse(line)
	if err != nil {
		return false, "ERROR " + err.Error()
	}
	defer func() {
		// The checker panics where TLC would stop with an evaluation error.
		if x := recover(); x != nil {
			ok, msg = false, fmt.Sprintf("ERROR %v", x)
		}
	}()
	v.c.Next(ev)
	if v.c.Done {
		return false, v.c.Verdict.String()
	}
	return true, ""
}
