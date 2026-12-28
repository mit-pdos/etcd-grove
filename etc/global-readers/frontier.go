package main

import (
	"fmt"
	"os"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// -bodies FILE (with -whole, and -calls or -vars-of): is what the program reaches read only behind functions that the proof trusts?
// FILE says which functions' bodies the Lean model runs (bodies.py). For each root, of the functions it reaches:
//
//   - one with status `body` must not be among those looked for: it would be verified code that reads. This counts whoever calls it, a
//     trusted function too (a handler that net/http calls);
//   - the frontier: a function with any other status, or none, that one with a body calls and that reaches one looked for without
//     passing through a function with a body again. Printed where every call of the path has at most `direct` callees; the others
//     are counted, since the call graph gives a call by interface every method that exists.
//
// A closure has the status of the function it is written in. The compiler's wrappers (method values, promoted methods) have none and
// are walked through. A package's initializer (`init`, which calls its `init` functions) is not a function with a body: its reads are the subject of
// etc/omitted-inits.txt.
const direct = 2

func readBodies(file string) (map[string]string, error) {
	b, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	m := map[string]string{}
	for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
		p := strings.Split(l, "\t")
		if len(p) != 3 {
			return nil, fmt.Errorf("%s: %q is not package, function, status", file, l)
		}
		m[p[0]+"\t"+p[1]] = p[2]
	}
	return m, nil
}

// statusOf: of the function f is written in; "wrapper" for the compiler's, "initializer" for a package's, "" if bodies has no line.
func statusOf(bodies map[string]string, f *ssa.Function) string {
	for f.Parent() != nil {
		f = f.Parent()
	}
	if o := f.Origin(); o != nil {
		f = o
	}
	if f.Pkg != nil && f == f.Pkg.Func("init") {
		return "initializer"
	}
	if f.Pkg == nil || f.Synthetic != "" {
		return "wrapper"
	}
	n := f.Name()
	if r := f.Signature.Recv(); r != nil {
		t := r.Type().String()
		n = t[strings.LastIndex(t, ".")+1:] + "." + n
		if i := strings.Index(t, "["); i >= 0 {
			t = t[:i]
			n = t[strings.LastIndex(t, ".")+1:] + "." + f.Name()
		}
	}
	if k, ok := strings.CutPrefix(n, "init#"); ok { // init#1 is the first init function, init.0 in the translation
		var i int
		fmt.Sscan(k, &i)
		n = fmt.Sprintf("init.%d", i-1)
	}
	return bodies[f.Pkg.Pkg.Path()+"\t"+n]
}

// frontier prints the answer for the root that was followed last, and returns how many functions with a body are looked for.
func (a *analysis) frontier(root string, bodies map[string]string, hit []*ssa.Function) int {
	next, _ := a.followed()
	isHit := map[*ssa.Function]bool{}
	bad := 0
	for _, h := range hit {
		isHit[h] = true
		if statusOf(bodies, h) == "body" {
			bad++
			fmt.Printf("%s: A TRANSLATED BODY READS: %s\n", root, h)
		}
	}
	status := map[*ssa.Function]string{}
	counts := map[string]int{}
	for f := range a.last.reached {
		s := statusOf(bodies, f)
		status[f] = s
		if f.Parent() == nil {
			counts[s]++
		}
	}
	// a path from g to one looked for, by calls of at most `most` callees, through no function with a body
	path := func(g *ssa.Function, most int) []string {
		parent := map[*ssa.Function]*ssa.Function{g: nil}
		for work := []*ssa.Function{g}; len(work) > 0; work = work[1:] {
			if isHit[work[0]] {
				return chain(parent, work[0])
			}
			for _, e := range next[work[0]] {
				if _, ok := parent[e.to]; !ok && e.width <= most && status[e.to] != "body" && status[e.to] != "initializer" {
					parent[e.to] = work[0]
					work = append(work, e.to)
				}
			}
		}
		return nil
	}
	type entry struct {
		from map[string]bool
		g    *ssa.Function
	}
	near, far := map[*ssa.Function]*entry{}, map[*ssa.Function]bool{}
	for f := range a.last.reached {
		if status[f] != "body" {
			continue
		}
		seen := map[*ssa.Function]bool{f: true}
		type item struct {
			f *ssa.Function
			d bool
		}
		for work := []item{{f, true}}; len(work) > 0; work = work[1:] {
			for _, e := range next[work[0].f] {
				d := work[0].d && e.width <= direct
				switch status[e.to] {
				case "body", "initializer":
				case "wrapper":
					if !seen[e.to] {
						seen[e.to] = true
						work = append(work, item{e.to, d})
					}
				default:
					if !d {
						far[e.to] = true
						continue
					}
					if near[e.to] == nil {
						near[e.to] = &entry{map[string]bool{}, e.to}
					}
					near[e.to].from[f.String()] = true
				}
			}
		}
	}
	fmt.Printf("%s: reaches %d functions with a body, %d from a model, %d trusted, %d declared, %d not in the translations; %d of the first read\n",
		root, counts["body"], counts["model"], counts["trusted"], counts["names"], counts[""], bad)
	var out []string
	wide := 0
	for g, e := range near {
		p := path(g, direct)
		if p == nil {
			far[g] = true
			continue
		}
		var from []string
		for f := range e.from {
			from = append(from, f)
		}
		sort.Strings(from)
		s := status[g]
		if s == "" {
			s = "not translated"
		}
		out = append(out, fmt.Sprintf("  FRONTIER %s (%s), called by %d with a body: %s\n    %s", g, s, len(from), from[0], strings.Join(p, "\n    > ")))
	}
	for g := range far {
		if e := near[g]; (e == nil || path(g, direct) == nil) && path(g, len(a.fns)) != nil {
			wide++
		}
	}
	sort.Strings(out)
	for _, l := range out {
		fmt.Println(l)
	}
	fmt.Printf("%s: frontier: %d functions; %d more only by a call of more than %d callees\n", root, len(out), wide, direct)
	return bad
}
