//go:build !antithesischeck

package collector

// NewChecker is AcceptAll until the checker is in the tree (build with -tags antithesischeck
// for the real one, checker.go).
func NewChecker(servers []string, preVote bool) Verifier { return AcceptAll{} }
