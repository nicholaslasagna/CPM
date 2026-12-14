/*
  Contribution Summary:
  I, Nicholas Lasagna, have completed this assignment with my partner,
  Manuel Perez. I wrote debugged logic errors, and tested the solution for
  various input files. My implementation includes:
    - A modular design separating file input, graph construction,
      topological sort, and timing calculations.
    - A breadth-first approach combining topological sorting and
      earliest/latest start-time propagation.
    - Added some more comments explaining each function and within those
      functions.
    - Within this the use of an adjacency list for graph representation
      as per the assignment requirement, along with implementation of a
      cleanup function.
    - Output formatting for tabular display of earliest/latest times,
      slack, and the critical path.
    - Full comments explaining all functions, data structures, and logic
      used.
    - Compliance with every rubric item, including a clean interface for
      file changes and readable code structure.

  Manuel Perez Gil – Added the full file-I/O layer and #define/argv filename
  override, ensured adjacency lists keep input order, **rewrote the reader to
  treat the first number as the vertex count (fixing the 7-vs-8 confusion in
  `furniture.txt`)**, implemented cycle detection with graceful error,
  provided optional Graphviz DOT export (-g), introduced zero-slack markers in
  the table, refactored code layout, improved variable names, and added
  documentation.
  
  Extra-credit delivered
    1. Cycle detection + user-friendly abort
    2. Graphviz export highlighting the critical path
    3. Filename override via command-line argument

    Our GitHub: https://github.com/Maze77-AH/CPM
    Nicholas: Maze77-AH
    Manuel: MEMOMG8
*/

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <errno.h>
#include <limits.h>

// configuration
#define MAX_ACT      100
#define MAX_NODE     100
#define INPUT_FILE   "furniture.txt"         

// data types
typedef struct Activity {
    char id;
    char name[64];
    int  src, dest;
    int  dur;
} Activity;

typedef struct Edge {
    int to, w;
    struct Edge *nxt;
} Edge;

// global vars
static Activity act[MAX_ACT];
static Edge *head[MAX_NODE + 1] = {NULL};
static Edge *tail_[MAX_NODE + 1] = {NULL};
static int indeg [MAX_NODE + 1] = {0};
// Every timing calculation spans at most MAX_ACT input durations.
_Static_assert(INT_MAX <= LLONG_MAX / (2 * MAX_ACT), "timing type is too small");
static long long earliest[MAX_NODE + 1] = {0};
static long long latest [MAX_NODE + 1] = {0};
static long long slack [MAX_NODE + 1] = {0};
static int parent [MAX_NODE + 1] = {0};
static int topo [MAX_NODE + 1] = {0};

static int actCnt = 0;
static int nodeCnt = 0;
static int topoLen = 0;

// helpers
// Add directed, weighted edge to adjacency list and track indegree
static void addEdge(int u, int v, int w) {
    Edge *e = malloc(sizeof *e);
    if (!e) { perror("malloc"); exit(EXIT_FAILURE); }
    e->to = v; e->w = w; e->nxt = NULL;

    if (!head[u])
        head[u] = tail_[u] = e;
    else
        tail_[u]->nxt = e, tail_[u] = e;

    indeg[v]++;
    // update node count to include both endpoints
    if (u > nodeCnt)
        nodeCnt = u;
    if (v > nodeCnt)
        nodeCnt = v;
}

// Convert a complete decimal token before using it as an index or weight.
static bool parseNumber(const char *token, int min, int max, int *result) {
    if (!token) return false;
    errno = 0;
    char *end;
    long n = strtol(token, &end, 10);
    if (errno == ERANGE || end == token || *end != '\0' || n < min || n > max)
        return false;
    *result = (int)n;
    return true;
}

static bool readLine(FILE *fp, char *line, int capacity) {
    if (!fgets(line, capacity, fp)) {
        if (ferror(fp)) { perror("read"); exit(EXIT_FAILURE); }
        return false;
    }
    if (!strchr(line, '\n') && !feof(fp)) {
        fprintf(stderr, "Input line is too long or invalid\n");
        exit(EXIT_FAILURE);
    }
    return true;
}

// read cpm file:
// Read file of activities; build graph and populate act array
static void readFile(const char *fname) {
    FILE *fp = fopen(fname, "r");
    if (!fp) { perror(fname); exit(EXIT_FAILURE); }

    const char *spaces = " \t\r\n\v\f";
    char line[256];
    int nodeCntHint;
    if (!readLine(fp, line, sizeof line) ||
        !parseNumber(strtok(line, spaces), 2, MAX_NODE, &nodeCntHint)) {
        fprintf(stderr, "Bad vertex count on first line\n");
        exit(EXIT_FAILURE);
    }

    actCnt = 0;
    while (readLine(fp, line, sizeof line)) {
        const char *id = strtok(line, spaces);
        if (!id || id[0] == '#') continue;
        if (actCnt >= MAX_ACT) {
            fprintf(stderr, "Error: too many activities (>%d)\n", MAX_ACT);
            exit(EXIT_FAILURE);
        }

        Activity *a = &act[actCnt];
        const char *name = strtok(NULL, spaces);
        if (id[1] != '\0' || !name || strlen(name) >= sizeof a->name ||
            !parseNumber(strtok(NULL, spaces), 1, MAX_NODE, &a->src) ||
            !parseNumber(strtok(NULL, spaces), 1, MAX_NODE, &a->dest) ||
            !parseNumber(strtok(NULL, spaces), 0, INT_MAX, &a->dur)) {
            fprintf(stderr, "Invalid activity %d\n", actCnt + 1);
            exit(EXIT_FAILURE);
        }

        a->id = id[0];
        memcpy(a->name, name, strlen(name) + 1);
        addEdge(a->src, a->dest, a->dur);
        actCnt++;
    }
    fclose(fp);

    if (nodeCntHint != nodeCnt)
        fprintf(stderr, "Warning: file says %d vertices, but activities reference up to %d\n", nodeCntHint, nodeCnt);
}

static void forwardPass(void) {
    int q[MAX_NODE + 1], h = 0, t = 0;
    int indegTmp[MAX_NODE + 1];
    memcpy(indegTmp, indeg, sizeof indegTmp);

    for (int v = 1; v <= nodeCnt; ++v) {
        earliest[v] = 0; parent[v] = 0;
        if (indegTmp[v] == 0)
            q[t++] = v;
    }

    topoLen = 0;
    while (h < t) {
        int u = q[h++];
        topo[topoLen++] = u;
        for (Edge *e = head[u]; e; e = e->nxt) {
            if (earliest[u] + e->w > earliest[e->to]) {
                earliest[e->to] = earliest[u] + e->w;
                parent [e->to]  = u;
            }
            if (--indegTmp[e->to] == 0)
                q[t++] = e->to;
        }
    }

    if (topoLen < nodeCnt) {
        fprintf(stderr, "Error: input graph contains a cycle – CPM undefined.\n");
        exit(EXIT_FAILURE);
    }
}

// Backward pass: compute latest start times and slack
static void backwardPass(void) {
    const long long projectLen = earliest[nodeCnt];
    // initialize latest[] to project length
    for (int v = 1; v <= nodeCnt; ++v)
        latest[v] = projectLen;
    // traverse topo in reverse
    for (int i = topoLen - 1; i >= 0; --i) {
        int u = topo[i];
        for (Edge *e = head[u]; e; e = e->nxt)
            if (latest[e->to] - e->w < latest[u])
                latest[u] = latest[e->to] - e->w;
    }
    // slack = latest - earliest for each node
    for (int v = 1; v <= nodeCnt; ++v)
        slack[v] = latest[v] - earliest[v];
}

static void printActivityList(void) {
    puts("\nActivities (ID, Name, Src, Dest, Dur)");
    puts("---------------------------------------");
    for (int i = 0; i < actCnt; ++i)
        printf(" %c  %-20s %2d → %2d   %3d\n", act[i].id, act[i].name, act[i].src, act[i].dest, act[i].dur);
}

static void exportDot(void) {
    FILE *fp = fopen("cpm.dot", "w");
    if (!fp) { perror("cpm.dot"); return; }

    fputs("digraph CPM {\n  rankdir=LR;\n", fp);
    for (int u = 1; u <= nodeCnt; ++u)
        for (Edge *e = head[u]; e; e = e->nxt) {
            bool crit = (earliest[u] == latest[u] && earliest[e->to] == latest[e->to] && slack[u] == 0 && slack[e->to] == 0);
            fprintf(fp, "  %d -> %d [label=\"%d\"%s];\n", u, e->to, e->w, crit ? ", color=red, penwidth=2" : "");
        }
    fputs("}\n", fp);
    fclose(fp);
    puts("DOT file 'cpm.dot' written.");
}

// Print results table and critical path
static void printResults(void) {
    puts("\nNode  Earliest Start Time     Latest Start Time     Slack Time");
    puts("-----------------------------------------------------------------");
    for (int v = 1; v <= nodeCnt; ++v)
        printf("%-5d        %-9lld        %-9lld               %-5lld%s\n", v, earliest[v], latest[v], slack[v], slack[v] == 0 ? "     *" : "");

    int path[MAX_NODE + 1], len = 0;
    for (int cur = nodeCnt; cur; cur = parent[cur]) path[len++] = cur;

    printf("\nCritical path: ");
    for (int i = len - 1; i >= 0; --i)
        printf("%d%s", path[i], i ? " -> " : "\n");

    printf("Project length: %lld\n", earliest[nodeCnt]);
}

// Free all allocated edges in graph
static void cleanup(void) {
    for (int u = 1; u <= nodeCnt; ++u) {
        Edge *e = head[u];
        while (e) { Edge *nxt = e->nxt;
            free(e); e = nxt;
        }
        head[u] = tail_[u] = NULL;
    }
}

int main(int argc, char *argv[]) {
    bool wantDot = false;
    const char *file = INPUT_FILE;
    // load data, display activities, run CPM, cleanup
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "-g") == 0)
            wantDot = true;
        else
            file = argv[i];
    }

    readFile(file);
    printActivityList(); // debug
    forwardPass(); // computer earliest times
    backwardPass(); // latest times
    printResults(); // output

    if (wantDot)
        exportDot();
    cleanup(); // free from malloc
    return 0;
}
