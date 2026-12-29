# -*- coding: utf-8 -*-
"""
MERIDIAN LOGISTICS -- formal constraint model
Instance: FG-E75D5A6F90
Solver: Z3 Optimize (integer constraint programming / SMT).

Reconciliation:
- Section E is guidance only and is NOT constrained.
- Section E2 requires exactly 3 jobs on M1.
- Section F's J18/M5 bar is waived by governing Section G; J18 uses all
  Section B clearances, including M5.
"""
import json
from z3 import Int, If, Sum, Optimize, sat, Or

INSTANCE = "FG-E75D5A6F90"
JOBS = [f"J{i}" for i in range(1, 19)]
LINES = ["M1", "M2", "M3", "M4", "M5", "M6"]
PRIORITY = {line: i for i, line in enumerate(LINES, start=1)}

COST = {
    "J1":  {"M1":9,"M2":13,"M3":10,"M4":3,"M5":11,"M6":12},
    "J2":  {"M1":7,"M2":13,"M3":7,"M4":8,"M5":1,"M6":9},
    "J3":  {"M1":9,"M2":3,"M3":7,"M4":8,"M5":12,"M6":10},
    "J4":  {"M1":12,"M2":7,"M3":13,"M4":2,"M5":8,"M6":9},
    "J5":  {"M1":11,"M2":9,"M3":3,"M4":12,"M5":8,"M6":8},
    "J6":  {"M1":10,"M2":13,"M3":1,"M4":13,"M5":13,"M6":13},
    "J7":  {"M1":9,"M2":8,"M3":9,"M4":11,"M5":9,"M6":3},
    "J8":  {"M1":13,"M2":7,"M3":7,"M4":8,"M5":11,"M6":3},
    "J9":  {"M1":10,"M2":11,"M3":11,"M4":7,"M5":1,"M6":9},
    "J10": {"M1":9,"M2":1,"M3":11,"M4":13,"M5":9,"M6":7},
    "J11": {"M1":13,"M2":9,"M3":9,"M4":3,"M5":9,"M6":7},
    "J12": {"M1":11,"M2":10,"M3":1,"M4":9,"M5":13,"M6":9},
    "J13": {"M1":2,"M2":13,"M3":11,"M4":7,"M5":1,"M6":7},
    "J14": {"M1":3,"M2":13,"M3":7,"M4":8,"M5":12,"M6":9},
    "J15": {"M1":12,"M2":10,"M3":9,"M4":9,"M5":1,"M6":8},
    "J16": {"M1":12,"M2":3,"M3":8,"M4":11,"M5":11,"M6":13},
    "J17": {"M1":1,"M2":9,"M3":7,"M4":11,"M5":8,"M6":13},
    "J18": {"M1":13,"M2":8,"M3":8,"M4":13,"M5":1,"M6":8},
}

# Section B exactly. Section G explicitly preserves J18's M5 clearance.
ELIGIBLE = {
    "J1":  ["M4","M5","M6"],
    "J2":  ["M3","M5"],
    "J3":  ["M1","M2","M6"],
    "J4":  ["M2","M4"],
    "J5":  ["M3","M5","M6"],
    "J6":  ["M2","M3","M5"],
    "J7":  ["M1","M2","M3","M6"],
    "J8":  ["M1","M2","M3","M6"],
    "J9":  ["M1","M5"],
    "J10": ["M2","M3","M5"],
    "J11": ["M1","M3","M4","M5"],
    "J12": ["M1","M2","M3","M4"],
    "J13": ["M1","M5","M6"],
    "J14": ["M1","M2","M5"],
    "J15": ["M1","M3","M4","M5"],
    "J16": ["M2","M3","M6"],
    "J17": ["M1","M3"],
    "J18": ["M1","M2","M3","M5"],
}

# Section C: same-line exclusions.
SEPARATIONS = [
    ("J14","J3"),
    ("J12","J7"),
    ("J14","J6"),
    ("J13","J4"),
    ("J11","J8"),
]

# Section D: first job is on a strictly higher-priority line tier
# (a smaller tier number) than the second job.
PRECEDENCE = [
    ("J6","J1"),
    ("J17","J16"),
    ("J14","J9"),
    ("J10","J18"),
]

CAPACITY = 4
EXACT_M1 = 3
OBJECTIVE_TARGET = 36

def solve():
    solver = Optimize()
    solver.set(priority="lex")
    assignment = {job: Int(job) for job in JOBS}

    for job in JOBS:
        solver.add(assignment[job] >= 1, assignment[job] <= len(LINES))
        allowed_tiers = [PRIORITY[line] for line in ELIGIBLE[job]]
        solver.add(Or(*[assignment[job] == tier for tier in allowed_tiers]))

    # Section A: no line receives more than four jobs.
    for line in LINES:
        tier = PRIORITY[line]
        count = Sum([If(assignment[job] == tier, 1, 0) for job in JOBS])
        solver.add(count <= CAPACITY)

    # Section E2: exactly three jobs on M1 (equality, not <= or >=).
    solver.add(Sum([If(assignment[job] == PRIORITY["M1"], 1, 0)
                    for job in JOBS]) == EXACT_M1)

    for left, right in SEPARATIONS:
        solver.add(assignment[left] != assignment[right])

    for higher_job, lower_job in PRECEDENCE:
        solver.add(assignment[higher_job] < assignment[lower_job])

    total_cost = Sum([
        If(assignment[job] == PRIORITY[line], COST[job][line], 0)
        for job in JOBS for line in LINES
    ])
    solver.add(total_cost <= OBJECTIVE_TARGET)
    solver.minimize(total_cost)

    result = solver.check()
    if result != sat:
        raise RuntimeError(f"Z3 returned {result}")

    model = solver.model()
    chosen = {
        job: LINES[model.eval(assignment[job]).as_long() - 1]
        for job in JOBS
    }
    objective = sum(COST[job][line] for job, line in chosen.items())

    # Independent post-solve validation of every hard rule.
    assert len(chosen) == len(JOBS)
    assert all(chosen[j] in ELIGIBLE[j] for j in JOBS)
    assert all(sum(chosen[j] == m for j in JOBS) <= CAPACITY for m in LINES)
    assert sum(chosen[j] == "M1" for j in JOBS) == EXACT_M1
    assert all(chosen[a] != chosen[b] for a,b in SEPARATIONS)
    assert all(PRIORITY[chosen[a]] < PRIORITY[chosen[b]] for a,b in PRECEDENCE)
    assert objective <= OBJECTIVE_TARGET

    return {
        "instance": INSTANCE,
        "assignment": chosen,
        "objective": objective,
        "target": OBJECTIVE_TARGET,
        "solver": "Z3 Optimize",
        "status": str(result),
        "line_counts": {m: sum(chosen[j] == m for j in JOBS) for m in LINES},
        "cost_by_job": {j: COST[j][chosen[j]] for j in JOBS},
    }

if __name__ == "__main__":
    print(json.dumps(solve(), indent=2))
