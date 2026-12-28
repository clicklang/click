verifying "cJSON.c";

cJSON_bool cJSON_IsInvalid(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 0 { 1 } else { 0 });
}

cJSON_bool cJSON_IsFalse(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 1 { 1 } else { 0 });
}

cJSON_bool cJSON_IsTrue(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 2 { 1 } else { 0 });
}

cJSON_bool cJSON_IsBool(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 3) != 0 { 1 } else { 0 });
}

cJSON_bool cJSON_IsNull(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 4 { 1 } else { 0 });
}

cJSON_bool cJSON_IsNumber(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 8 { 1 } else { 0 });
}

cJSON_bool cJSON_IsString(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures (item->type & 255) == 16 implies result == 1;
    ensures (item->type & 255) != 16 implies result == 0;
}

cJSON_bool cJSON_IsArray(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 32 { 1 } else { 0 });
}

cJSON_bool cJSON_IsObject(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 64 { 1 } else { 0 });
}

cJSON_bool cJSON_IsRaw(const cJSON* const item) {
    requires item != 0;
    views item->type;
    ensures result == (if (item->type & 255) == 128 { 1 } else { 0 });
}

char* cJSON_GetStringValue(const cJSON* const item) {
    requires item != 0;
    views item->type;
    views item->valuestring;
    ensures (item->type & 255) == 16 implies result == item->valuestring;
    ensures (item->type & 255) != 16 implies result == 0;
}
