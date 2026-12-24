package main

import (
	"go/types"
	"os/exec"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

const td = "github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/"

func TestToy(t *testing.T)  { check(t, td+"toy", 13, 5) }
func TestToy2(t *testing.T) { check(t, td+"toy2", 1, 1) }

func check(t *testing.T, toy string, reads, cleans int) {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	var read, clean []string
	s := pkgs[0].Types.Scope()
	for _, n := range s.Names() {
		if _, ok := s.Lookup(n).(*types.Func); !ok {
			continue
		}
		if strings.HasPrefix(n, "Read") {
			read = append(read, toy+"."+n)
		} else if strings.HasPrefix(n, "Clean") {
			clean = append(clean, toy+"."+n)
		}
	}
	if len(read) != reads || len(clean) != cleans {
		t.Fatal(read, clean)
	}
	v := []string{toy + ".V"}
	if got := run(pkgs, v, clean, read, false, "", nil); got != 0 {
		t.Error("status", got)
	}
	// every Read function is a failure as a root, and a Clean one as a control
	for _, r := range read {
		if run(pkgs, v, []string{r}, nil, false, "", nil) != 1 {
			t.Error("missed", r)
		}
	}
	if run(pkgs, v, nil, clean[:1], false, "", nil) != 1 {
		t.Error("a clean control must fail")
	}
}

// Bad functions leave or set the field nil, OK functions do not.
func TestField(t *testing.T) {
	toy := td + "toyfield"
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, toy)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatal(err)
	}
	n := 0
	for _, f := range pkgs[0].Types.Scope().Names() {
		want := 0
		if strings.HasPrefix(f, "Bad") {
			want = 1
		} else if !strings.HasPrefix(f, "OK") {
			continue
		}
		n++
		if got := run(pkgs, nil, []string{toy + "." + f}, nil, false, toy+".S.H", nil); got != want {
			t.Error(f, got)
		}
	}
	if n != 14 {
		t.Error("functions", n)
	}
}

func TestVet(t *testing.T) {
	if out, err := exec.Command("go", "vet", ".").CombinedOutput(); err != nil {
		t.Fatalf("%s", out)
	}
}
