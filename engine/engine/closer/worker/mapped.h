/* The pinned data the bootstrap maps before sealing (R-2 §3, "The installed bootstrap maps the
 * exact pinned image and data and resolves its fixed imports").
 *
 * /arta/data/MODULES lists the worker's fixed root imports and, for every module of their closure,
 * its olean and IR parts:
 *   root <Module>
 *   module <Module> <number of olean parts> <number of IR parts>
 *   file <path relative to /arta/data>          (one line per part, oleans first)
 * Every listed file is mapped privately, at the base address recorded in its header when that is
 * free, and its descriptor is closed before the filter is installed. After sealing, Lean's own
 * olean reader runs unchanged over these mappings through the virtual descriptors of runtime.c. */
#ifndef ARTA_WORKER_MAPPED_H
#define ARTA_WORKER_MAPPED_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ARTA_DATA_DIR "/arta/data/"

struct arta_mapped_file {
    char *path;          /* "/arta/data/<relative path>" */
    unsigned char *data; /* the private mapping */
    size_t size;
    int at_base;         /* mapped at the base address recorded in the header */
    size_t position;     /* the virtual descriptor's read position */
    int open;
};

/* One module parsed from /arta/data/MODULES, slicing `arta_files[first_file .. +oleans+irs)`. */
struct arta_module {
    char *name;
    size_t first_file, oleans, irs;
};

/* Pre-mapped tables populated by `bootstrap.c` before `arta_seal` and read by `runtime.c`. */
extern struct arta_mapped_file *arta_files;
extern size_t arta_file_count;
extern struct arta_module *arta_modules;
extern size_t arta_module_count;
extern char **arta_roots;
extern size_t arta_root_count;

/* The stack limit observed before sealing; served to the runtime's stack-size query. */
extern unsigned long long arta_stack_limit;

#ifdef __cplusplus
}
#endif

#endif
